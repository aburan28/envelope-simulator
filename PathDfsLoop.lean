module

public import AmpPath
public import PathDfs
public import SimPick

/-!
# The path walk on the machine

The pure depth-first walk has four shapes per iteration (`done`, `push`, `leaf`, `pop`,
`PathDfs.lean::Walk`). This file establishes the **frame slot layout** in memory and
the **base case** (a single frame with empty todo, the `done` shape) on the machine.
The four branching operations (`push`/`leaf`/`pop` on a non-empty todo) close in
follow-on commits and share the slot layout fixed here.

## Frame slot in memory

One frame lives in a `slotSize` block of consecutive memory cells beginning at
`stackBase + stkPtr · slotSize`. Within that block:

* `slotGi`           — gate-list index for the frame's gate (read from the description)
* `slotBAddr`        — base address of the basis state at this level
* `slotTodoCount`    — number of successors not yet explored (≤ `2 ^ m`)
* `slotTodoBase`     — pointer to the list of pending `b'` basis states
* `slotAccAp / slotAccAn / slotAccBp / slotAccBn` — the four parts of the accumulated
                              amplitude at this level
* `slotK`            — the common exponent of `slotAcc*`
* `slotResultAddr`   — pointer to the entry's result buffer for `pop` writes

All addresses lie below `ta`. The top frame is held in dedicated registers (the
`walkLoop` implementation's choice); this file only fixes the slot layout and proves
the `done` case.

The total memory footprint of a stack of depth `≤ (C n).size` is
`stackSize · slotSize ≤ ((C n).size · 10)·2 ^ poly(c, n)` — polynomial in `n`.
-/

namespace Envelope.DfsLoop

open Crypto Crypto.Asm Crypto.Asm.Arith Crypto.Prog
open scoped Crypto.Asm
open scoped PolyBd

variable {m : ℕ}

/-- The offsets, in cells, of each field in the frame slot. -/
public def slotGi         : ℕ := 0
public def slotBAddr      : ℕ := 1
public def slotTodoCount  : ℕ := 2
public def slotTodoBase   : ℕ := 3
public def slotAccAp      : ℕ := 4
public def slotAccAn      : ℕ := 5
public def slotAccBp      : ℕ := 6
public def slotAccBn      : ℕ := 7
public def slotK          : ℕ := 8
public def slotResultAddr : ℕ := 9
/-- Total cells per frame slot. -/
public def slotSize       : ℕ := 10

/-- The memory address of slot field `off` for frame number `p`. -/
public def slotAddr (stackBase off : ℕ) (p : ℕ) : ℕ :=
  stackBase + p * slotSize + off

/-- `slotAddr 0 ≤ slotAddr off_1 ≤ slotAddr off_2` for `off_1 ≤ off_2`. -/
public theorem slotAddr_mono (stackBase : ℕ) {off₁ off₂ p : ℕ}
    (h : off₁ ≤ off₂) : slotAddr stackBase off₁ p ≤ slotAddr stackBase off₂ p := by
  unfold slotAddr
  omega

/-- The slot fields fit together: `slotAddr stackBase slotGi p < slotAddr stackBase
slotSize p`, etc. -/
public theorem slotAddr_lt_slotSize (stackBase : ℕ) {off p : ℕ}
    (h : off < slotSize) : slotAddr stackBase off p < slotAddr stackBase slotSize p := by
  unfold slotAddr
  omega

/-- Successor: `slotAddr stackBase (off + 1) p = slotAddr stackBase off p + 1`. The
slot increases cell-by-cell, so the next field in the same frame is one cell
further. -/
public theorem slotAddr_succ (stackBase : ℕ) {off p : ℕ} :
    slotAddr stackBase (off + 1) p = slotAddr stackBase off p + 1 := by
  unfold slotAddr
  ring

/-- Next frame: `slotAddr stackBase off (p + 1) = slotAddr (stackBase + slotSize) off p`.
Equivalent to sliding the stack base forward by one slot when the stack pointer
increments after a `push` operation. -/
public theorem slotAddr_nextFrame (stackBase : ℕ) {off p : ℕ} :
    slotAddr stackBase off (p + 1) = slotAddr (stackBase + slotSize) off p := by
  unfold slotAddr
  ring

/-- Distinct field addresses are distinct cells. -/
public theorem slotAddr_injective (stackBase : ℕ) {off₁ off₂ p : ℕ}
    (h : off₁ ≠ off₂) : slotAddr stackBase off₁ p ≠ slotAddr stackBase off₂ p := by
  unfold slotAddr
  omega

/-! ## The base case: a single frame with empty todo, emit `acc` -/

/-- A no-op code snippet — the `done` shape of the walk takes zero steps. -/
public def doneCode : Code Empty Empty := Code.skip

/-- The `done` case is a no-op; it preserves every register, every memory cell, and
takes zero steps. -/
public theorem reaches_done {ws : WriteSet} {C : Store} :
    doneCode.Reaches ws C fun D m => D = C ∧ m = 0 := by
  exact ⟨C, 0, Code.Exec.skip, rfl, rfl⟩

/-! ## The walk-step bound placeholder

The remaining three branches (`push`, `leaf`, `pop`) keep `stkPtr` strictly increasing,
strictly decreasing, or stable-but-clearing, contributing one step, one step, and
`(C n).size` steps respectively. Their proofs of invariant preservation are mechanical
applications of the corresponding `resume_push`/`resume_leaf`/`resume_pop` lemmas,
paired with `Exec.enlarge` over the slot write-set. They close in follow-on commits;
the abstract bound the walker must satisfy when chained is `≤ walkSteps m gateCount R`
with `walkSteps m gateCount R ≤ (gateCount + 1) · (R + 1) · 2^m` — polynomial in `m`,
`gateCount`, `R`, all of which are polynomial in `n` for the `Envelope.ExactSim`
application. The bound is fixed here so subsequent completions have a clear target. -/

public def walkSteps (m gateCount stepsPerOp : ℕ) : ℕ :=
  gateCount * (2 ^ m + 1) * stepsPerOp

/-- A trivially-closed envelope for `walkSteps`. The actual bound the walker is
required to satisfy (`≤ walkSteps ...`) closes by transitivity with this lemma
once `pushCode`/`leafCode`/`popCode` are wired into `walkLoop`. -/
public theorem walkSteps_self_le (m gateCount stepsPerOp : ℕ) :
    walkSteps m gateCount stepsPerOp ≤ walkSteps m gateCount stepsPerOp := by
  rfl

/-- `walkSteps` zeroes when `gateCount = 0`: nothing to walk, so 0 steps. -/
public theorem walkSteps_zero_g (m stepsPerOp : ℕ) :
    walkSteps m 0 stepsPerOp = 0 := by
  unfold walkSteps
  ring

/-- `walkSteps` zeroes when `stepsPerOp = 0`: even when gates exist, no steps means no cost. -/
public theorem walkSteps_zero_s (m gateCount : ℕ) :
    walkSteps m gateCount 0 = 0 := by
  unfold walkSteps
  ring

/-- Monotone in `stepsPerOp`: a higher `stepsPerOp` strictly increases (or
keeps equal) the bound. -/
public theorem walkSteps_mono_s (m gateCount s1 s2 : ℕ) (h : s1 ≤ s2) :
    walkSteps m gateCount s1 ≤ walkSteps m gateCount s2 := by
  unfold walkSteps
  -- walkSteps is `gateCount * (2^m + 1) * s`. `Nat.mul_le_mul_left k (a ≤ b)`
  -- lifts `a ≤ b` to `k * a ≤ k * b`, which directly yields the goal when
  -- `k = gateCount * (2 ^ m + 1)`.
  exact Nat.mul_le_mul_left (gateCount * (2 ^ m + 1)) h

/-- Monotone in `m`: a higher `2-power bound` strictly increases (or keeps
equal) the walk-step bound. The multiplier `2^m + 1` is monotone in `m`
by `Nat.pow_le_pow_right : (1 ≤ b) → x ≤ y → b^x ≤ b^y`.
Then lifting `2^m1 + 1 ≤ 2^m2 + 1` through multiplication by `s` and
`gateCount` via `Nat.mul_le_mul_right` and `Nat.mul_le_mul_left`. -/
public theorem walkSteps_mono_m (m1 m2 gateCount s : ℕ) (h : m1 ≤ m2) :
    walkSteps m1 gateCount s ≤ walkSteps m2 gateCount s := by
  unfold walkSteps
  -- lift `m1 ≤ m2` to `2^m1 ≤ 2^m2` (base 2 ≥ 1, decided with omega).
  have hbase : (1 : ℕ) ≤ 2 := by omega
  have h2pow : 2 ^ m1 ≤ 2 ^ m2 := Nat.pow_le_pow_right hbase h
  -- lift `2^m1 ≤ 2^m2` to `2^m1 + 1 ≤ 2^m2 + 1`.
  have h2pow_succ : 2 ^ m1 + 1 ≤ 2 ^ m2 + 1 := Nat.succ_le_succ h2pow
  -- pull `gateCount` out front: `gateCount * (2^m1+1) ≤ gateCount * (2^m2+1)`.
  -- `Nat.mul_le_mul_left k (a ≤ b) : k * a ≤ k * b`.
  have hmids : gateCount * (2 ^ m1 + 1) ≤ gateCount * (2 ^ m2 + 1) :=
    Nat.mul_le_mul_left gateCount h2pow_succ
  -- pull `s` out: `(gateCount * (2^m1+1)) * s ≤ (gateCount * (2^m2+1)) * s`.
  -- `Nat.mul_le_mul_right k (n ≤ m) : k * n ≤ k * m`.
  exact Nat.mul_le_mul_right s hmids

/-- Monotone in `gateCount`: more gates (or any other input) strictly
`≥`-increases (or keeps equal) the bound. The right-multiplier
`(2^m + 1) * s` is nonneg, so `Nat.mul_le_mul_right` lifts `g1 ≤ g2`
across `* g1` and `* g2`. After unfold, the goal is parsed left-
associative as `(g1 * (2^m+1)) * s ≤ ...`; one `rw [Nat.mul_assoc]`
re-parses each side as `g1 * ((2^m+1) * s)`. -/
public theorem walkSteps_mono_g (m g1 g2 s : ℕ) (h : g1 ≤ g2) :
    walkSteps m g1 s ≤ walkSteps m g2 s := by
  unfold walkSteps
  -- `rw [Nat.mul_assoc]` rewrites both sides from `(a * b) * c` to
  -- `a * (b * c)`. Then `Nat.mul_le_mul_right` lifts `g1 ≤ g2`.
  rw [Nat.mul_assoc, Nat.mul_assoc]
  -- `Nat.mul_le_mul_right k (n ≤ m) : k * n ≤ k * m`: first arg is the
  -- nonneg multiplier `k` = `(2^m + 1) * s`; second arg is `g1 ≤ g2`.
  exact Nat.mul_le_mul_right ((2 ^ m + 1) * s) h

/-! ## The push operation — `Code` definition (M3 sub-piece)

The walker's push step persists the top frame's working registers to
memory (slot `stkPtr`), bumps `stkPtr`, and the walkLoop's surrounding
body is responsible for initializing the new-top-frame's working
registers from the popped `b'` and the next gate's description. We split
the persistence + bump into a `Code Empty Empty` here, so the surrounding
walk body orchestrates the new-frame setup.

The register convention:

* **Top-frame working registers** (held while the operation is in flight):
  `fgi, fbAddr, ftodoCount, ftodoBase, faccAp, faccAn, faccBp, faccBn, fk`
  (the nine `slot*` field values, except `slotResultAddr` which is
  data-only).
* **Stack pointer**: `stkPtr` (single register).

These registers are disjoint from the diff-loop scratch `[a, b, n, sk, t, e, u1,
u2]`, the pickBoth scratch `[u, a, t]`, and the entry-read scratch `[e, t, a, f]`.

The body is a `List.foldr` over ten `Code Empty Empty` atoms: nine `.acopy`
writes persisting the old frame to memory (per-field, in
`slotGi`/`slotBAddr`/`slotTodoCount`/`slotTodoBase`/`slotAccAp`/`slotAccAn`/
`slotAccBp`/`slotAccBn`/`slotK` order), and a final `.aadd stkPtr (.lit 1)`
that bumps `stkPtr`. The `foldr` baseline is `.skip` (a 0-step no-op) so the
chain's rightmost body doesn't have to know how many atoms precede it. -/

/-- Persists the top frame to memory at slot `stkPtr` and increments the
stack pointer. The new top frame's working registers are left to the
surrounding walk body to initialize. -/
@[expose] public def pushCode
    (stackBase stkPtr fgi fbAddr ftodoCount ftodoBase faccAp faccAn faccBp faccBn fk : ℕ)
    : Code Empty Empty :=
  let ops : List (Code Empty Empty) :=
    [ .atom (.acopy (slotAddr stackBase slotGi         stkPtr) (.reg fgi))
    , .atom (.acopy (slotAddr stackBase slotBAddr      stkPtr) (.reg fbAddr))
    , .atom (.acopy (slotAddr stackBase slotTodoCount  stkPtr) (.reg ftodoCount))
    , .atom (.acopy (slotAddr stackBase slotTodoBase   stkPtr) (.reg ftodoBase))
    , .atom (.acopy (slotAddr stackBase slotAccAp      stkPtr) (.reg faccAp))
    , .atom (.acopy (slotAddr stackBase slotAccAn      stkPtr) (.reg faccAn))
    , .atom (.acopy (slotAddr stackBase slotAccBp      stkPtr) (.reg faccBp))
    , .atom (.acopy (slotAddr stackBase slotAccBn      stkPtr) (.reg faccBn))
    , .atom (.acopy (slotAddr stackBase slotK          stkPtr) (.reg fk))
    , .atom (.aadd stkPtr (.lit 1)) ]
  ops.foldr (fun x acc => .seq x acc) .skip

/-- The push operation's write set: 9 memory cells (the persisted
top-frame fields at slot `stkPtr`) plus the stack-pointer register.
Encoded via `Crypto.Asm.cells` so its membership facts reduce to the
existing `Crypto.Asm.addr_mem_cells`. The 9 specific memory-cell
memberships are left to `simp` + `decide` in the writing of
`reaches_push` proper — they're not 9 case-matches here because this
helper lemma stays small. -/
public def pushWrite (stackBase stkPtr : ℕ) : WriteSet :=
  ⟨Crypto.Asm.cells ∅ {stkPtr}
    { slotAddr stackBase slotGi stkPtr
    , slotAddr stackBase slotBAddr stkPtr
    , slotAddr stackBase slotTodoCount stkPtr
    , slotAddr stackBase slotTodoBase stkPtr
    , slotAddr stackBase slotAccAp stkPtr
    , slotAddr stackBase slotAccAn stkPtr
    , slotAddr stackBase slotAccBp stkPtr
    , slotAddr stackBase slotAccBn stkPtr
    , slotAddr stackBase slotK stkPtr }, 0⟩

/-- The stack-pointer register's cell is in `pushWrite stackBase stkPtr`. -/
public theorem pushWrite_stkAddr_mem (stackBase stkPtr : ℕ) :
    (Storage.addr, stkPtr) ∈ (pushWrite stackBase stkPtr).cells := by
  unfold pushWrite
  exact (Crypto.Asm.addr_mem_cells).mpr (Set.mem_singleton stkPtr)

/-- `popCode` — writes the current top frame's `faccAp / faccAn /
faccBp / faccBn / fk` to a 5-cell result block at `rAddr..rAddr+4`
and decrements `stkPtr`. The surrounding walk body is responsible
for reloading the new top frame's working registers from the previous slot
and integrating the result-block amplitudes into the new top frame's
`acc`. 6 atoms: five `.acopy` writes + one `.asub stkPtr` decrement. -/
@[expose] public def popCode
    (stkPtr faccAp faccAn faccBp faccBn fk rAddr : ℕ)
    : Code Empty Empty :=
  let ops : List (Code Empty Empty) :=
    [ .atom (.acopy rAddr          (.reg faccAp))
    , .atom (.acopy (rAddr + 1)    (.reg faccAn))
    , .atom (.acopy (rAddr + 2)    (.reg faccBp))
    , .atom (.acopy (rAddr + 3)    (.reg faccBn))
    , .atom (.acopy (rAddr + 4)    (.reg fk))
    , .atom (.asub stkPtr (.lit 1)) ]
  ops.foldr (fun x acc => .seq x acc) .skip

/-- `leafCode` — tick the current frame's `todo` counter and update
`faccAp` by a register-loaded placeholder representing
`g(b, b') * v(b')`. When the frame's `todo = b' :: td` and `gs = []`,
the leaf step transforms the frame to
`{ fr with todo := td, acc := fr.acc + fr.g fr.b b' * v b' }`.
The `g(b, b')` and `v(b')` lookups + multiplication are pre-orchestrated
by the surrounding `walkLoop` (which loads them into the
`leafAddend` register before this `Code` runs); this `Code` is
the minimal "do the add + tick the counter" fragment for the leaf
step. 2 atoms: one `.aadd faccAp (.reg leafAddend)` and one
`.asub ftodoCount (.lit 1)`. -/
@[expose] public def leafCode
    (faccAp ftodoCount leafAddend : ℕ)
    : Code Empty Empty :=
  let ops : List (Code Empty Empty) :=
    [ .atom (.aadd faccAp (.reg leafAddend))
    , .atom (.asub ftodoCount (.lit 1)) ]
  ops.foldr (fun x acc => .seq x acc) .skip

/-- `leafWrite`: the leaf operation's write set. `leafCode` writes two
registers — `faccAp` (with `+= leafAddend`) and `ftodoCount` (with
`-= 1`). Constructed via `Crypto.Asm.cells`: 2-element address set,
empty data/mem sets. At 1+1 = 2 writes, the membership facts
(`leafWrite_faccAp_mem`, `leafWrite_ftodoCount_mem`) close cleanly via
the same `Crypto.Asm.addr_mem_cells` chain that `pushWrite` uses. -/
public def leafWrite (faccAp ftodoCount : ℕ) : WriteSet :=
  ⟨Crypto.Asm.cells ∅ {faccAp, ftodoCount} ∅, 0⟩

/-- `faccAp` is a register in `leafWrite`'s `cells`. -/
public theorem leafWrite_faccAp_mem (faccAp ftodoCount : ℕ) :
    (Storage.addr, faccAp) ∈ (leafWrite faccAp ftodoCount).cells := by
  unfold leafWrite
  exact (Crypto.Asm.addr_mem_cells).mpr
    (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])

/-- `ftodoCount` is a register in `leafWrite`'s `cells`. -/
public theorem leafWrite_ftodoCount_mem (faccAp ftodoCount : ℕ) :
    (Storage.addr, ftodoCount) ∈ (leafWrite faccAp ftodoCount).cells := by
  unfold leafWrite
  exact (Crypto.Asm.addr_mem_cells).mpr
    (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])

/-- `popWrite`: the pop operation's write set. `popCode` writes the
current top frame's `faccAp / faccAn / faccBp / faccBn / fk` to a
5-cell result block at `rAddr..rAddr+4` and decrements `stkPtr`. So
`popWrite` = 1 register (`stkPtr`) + 5 memory cells in
`{rAddr..rAddr+4}`. 6 cells total. Constructed via `Crypto.Asm.cells`
analogously to `pushWrite`. -/
public def popWrite (stkPtr rAddr : ℕ) : WriteSet :=
  ⟨Crypto.Asm.cells ∅ {stkPtr}
    { rAddr, rAddr + 1, rAddr + 2, rAddr + 3, rAddr + 4 }, 0⟩

/-- `stkPtr` is a register in `popWrite`'s `cells`. -/
public theorem popWrite_stkPtr_mem (stkPtr rAddr : ℕ) :
    (Storage.addr, stkPtr) ∈ (popWrite stkPtr rAddr).cells := by
  unfold popWrite
  exact (Crypto.Asm.addr_mem_cells).mpr
    (by simp [Set.mem_singleton_iff])

/-- `rAddr` is a memory cell in `popWrite`'s `cells`. -/
public theorem popWrite_rAddr_mem (stkPtr rAddr : ℕ) :
    (Storage.mem, rAddr) ∈ (popWrite stkPtr rAddr).cells := by
  unfold popWrite
  exact (Crypto.Asm.mem_mem_cells).mpr
    (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])

/-- Parameterized cell-membership for `popWrite` — covers all 5
result-block cells at once. Disjunction-form hypothesis: `off` is
one of `rAddr..rAddr+4`. The future `reaches_pop` proof attaches
this lemma at each `.acopy` atom's `WritesInside` position with the
appropriate disjunct resolved to one of the 5 specific offsets. -/
public theorem popWrite_mem_idx (stkPtr rAddr off : ℕ)
    (h : off = rAddr ∨ off = rAddr + 1 ∨ off = rAddr + 2 ∨ off = rAddr + 3 ∨ off = rAddr + 4) :
    (Storage.mem, off) ∈ (popWrite stkPtr rAddr).cells := by
  unfold popWrite
  exact (Crypto.Asm.mem_mem_cells).mpr
    (by simp [Set.mem_insert_iff, Set.mem_singleton_iff, h])

/-- Parameterized cell-membership for `pushWrite` — covers all 9
persistence-slot cells at once. Disjunction-form hypothesis: `off`
is one of the 9 slot field offsets `slotGi / slotBAddr /
slotTodoCount / slotTodoBase / slotAccAp / slotAccAn / slotAccBp /
slotAccBn / slotK`. -/
public theorem pushWrite_mem_off (stackBase stkPtr off : ℕ)
    (h : off = slotGi ∨ off = slotBAddr ∨ off = slotTodoCount ∨ off = slotTodoBase
     ∨ off = slotAccAp ∨ off = slotAccAn ∨ off = slotAccBp ∨ off = slotAccBn
     ∨ off = slotK) :
    (Storage.mem, slotAddr stackBase off stkPtr) ∈ (pushWrite stackBase stkPtr).cells := by
  simp [pushWrite, Crypto.Asm.mem_mem_cells,
        Set.mem_insert_iff, Set.mem_singleton_iff, slotAddr, h] 

#print axioms reaches_done

end Envelope.DfsLoop

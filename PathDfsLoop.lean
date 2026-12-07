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

#print axioms reaches_done

end Envelope.DfsLoop

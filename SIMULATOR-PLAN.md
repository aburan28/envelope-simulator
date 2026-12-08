# The remaining step for `Machine.BQP ⊆ Machine.PSPACE`: a plan

Status 2026-12-06 (UTC). Everything below was read in the checkout
`/Volumes/SSD990-2/research-kb-sources/formal-math/lattices` and, where marked, run.

## 1. What is left

The development proves `Machine.BQP = TM2.BQP` and `Machine.PSPACE = TM2.PSPACE`
(`CryptoConsistency.Theorems.Classes`). `Target.lean` proves that the inclusion follows from one
statement, `Envelope.ExactSim C`: a Turing machine that, for a family of circuits `C`, returns
`Envelope.exactVerdict (C x.length) x` on input `x` within `poly c x.length` space.

All mathematics is done and machine-checked (`PathSum`, `AmpArith`, `AmpPath`, `AmpBound`,
`AmpProb`). What is left is a program with a certificate. It is long, but no longer unknown.

## 2. The route: the development's own verified compiler

**The chain below is validated**: `SimChain.lean` carries one hand-certified program (the
countdown of `SimToy.lean`) all the way to `TM2.PolySpaceStr (fun _ => [])`, using only the
development's theorems. Its proof is the template for the simulator's certification: run with a
small write set to know what is untouched, enlarge to `inMemory (.Iio B) B`, `within_of_long`,
`Machine.Outputs.of_code`, `inSpace`, then `MachineToTuring.polySpaceStr`.

The development certifies classical programs end to end. The names below are its own.

| Stage | Notion | Where |
|---|---|---|
| structured code | `Crypto.Asm.Code` (`skip`, `atom`, `seq`, `ite`, `loop`), semantics `Code.Exec M c C D n` and `Code.Reaches` with the loop rule `Code.Reaches.whileNot` | `Crypto/Asm/Syntax.lean`, `Exec.lean` |
| code runs on the machine | `Code.Exec.runs : c.Exec M C D n → c.lift.Runs Θ p N w C (.done a) Q tot` | `Crypto/Asm/Lift.lean` |
| space from time | `Code.within_of_long`: at most `2 ^ B` steps and writes below `B` give `Within` and `SpaceWithin` at `longBound N B` | `Crypto/Asm/LongRuns.lean` |
| output as a string | `Machine.Outputs.of_code` (postcondition `HoldsString y D`, see `HoldsString.of_result`) | `CryptoConsistency/Strings/Functions.lean` |
| string function, poly space | `PolySpaceExpTimeStr f` and `PolySpaceExpTimeStr.polySpaceStr` | `CryptoConsistency/Strings/Functions.lean` |
| to Turing machines | `MachineToTuring.Programs.polySpaceStr : Machine.PolySpaceStr f → TM2.PolySpaceStr f` | `CryptoConsistency/MachineToTuring/Programs.lean` |

On top of this sits a high-level language, `Crypto.Lang` (`Stmt`, `Proc`, with a `proc` syntax and
a library `Crypto.Lang.Lib` for naturals, bit arrays, buffers, vectors). For it the certificates
are automatic:

- `StrAlg.polySpaceExpTimeStr (P : StrAlg m 0 N) (hb : PolyBd b) (few : ∀ n, N n + 1 ≤ 2 ^ b n)
  (h : ∀ x, P.Returns x (f x)) : PolySpaceExpTimeStr f`
  (`Crypto/Lang/Program/Strings.lean`). Termination is automatic (loops are bounded), the step
  count and memory layout are computed by the compiler, and space follows. **The only manual
  obligation is functional correctness: `P.Returns x (f x)`.**
- `CircuitToMachine.exists_describer : TM2.Uniform C → Nonempty (Describer C)`: the uniformity
  printer already exists as a polynomial statement of this language.

So the simulator should be written as one statement of this language: fill a buffer with the
description (`Describer`), then run the simulator on the buffer and the input. The low-level
route (`Code` by hand) is complete too but makes termination, step counts and memory layout manual
work; it is what the compiler automates.

A program of the needed shape already exists in the development and is the model to imitate:
`CryptoConsistency/TuringToMachine/Run.lean`, a Turing-machine interpreter written as a `StrAlg`.

## 3. The simulator, as data

Input: the circuit's description words `C.words`, then the input `x`. All numbers below are
polynomially large in `n = |x|` for a circuit with `(C n).size ≤ poly c n` (`TM2.Uniform.size_le`):

- width `w`, gate count `T`, each at most `poly`;
- an amplitude `(a + b√2 + (c + d√2) i) / 2^k`: `k ≤ T` and coefficients of at most
  `(w + 5) · T + 1` bits (`AmpBound.lean`);
- the exact weight of a verdict: bounded in `AmpProb.exactProb_height`.

The algorithm is the one proved correct in `AmpPath.lean`: `evalTo`, a depth-first sum with one
basis word and one partial sum per gate, then `Amp.halfTest` on the exact weight of reading `1`.

## 4. Milestones

- **M0** (done, low-level form): `SimChain.lean` — every link from structured code to
  `TM2.PolySpaceStr`, on the empty string. A high-level (`StrAlg`) variant would exercise the
  automatic layout/cost tactics instead; optional.
- **M1** (started): arithmetic on naturals in the language; signed coefficients as sign and
  magnitude. Done: `reaches_mul` (`c := a * b` through `Macro.mulAdd`) and `reaches_subPos`
  (`t := a ∸ b`, keeping `a`; the comparison is the test `b ∸ a = 0`) in `SimArith.lean`.
  Done also: `reaches_mulParts` (`(ap - an)(bp - bn)` as `(ap·bp + an·bn, ap·bn + an·bp)`),
  which settles the representation: **positive and negative parts**, so addition and
  multiplication are branch-free, and squares are sign-blind (`(p - n)² = p² + n² - 2pn`), so the
  verdict's threshold compares naturals. The one case split is the test of a difference against
  zero, once per verdict.
  Done also: `reaches_addParts` in `SimParts.lean` — `(p, n) + (q, r) = (p + q, n + r)` —
  and `reaches_scale` in `SimScale.lean` — `a := a · 2^k` by a doubling loop (copy `a` to scratch,
  add the copy, decrement `k`; `Macro.addA` cannot add a register to itself).
  Done also: `SimBool.lean` — the Boolean layer of the **threshold test**: `reaches_notFlag`
  (`f = 1 ∸ x`), `reaches_andFlag` (`c = x · y` on 0/1 flags), `reaches_orFlag`
  (`o = 1 ∸ (1 ∸ x) · (1 ∸ y)`) and `reaches_leFlag` (`f = 1 ∸ (x ∸ y)`, the flag of `x ≤ y`, i.e.
  one difference against zero). With `le_test_iff`, branching on `x ∸ y = 0` decides `x ≤ y`.
  Done also: `SimNonneg.lean` — the verdict formula. `expr` is the branch-free expression as an
  `Arith` tree (the inputs are address registers holding the four parts `p, n, q, r`); `out` is the
  same formula on the parts; `out_eq` proves `out p n q r = if Amp.nonneg (p−n) (q−r) then 1 else 0`
  by the four sign cases (`out_of_le_le`, `out_of_le_lt` with `2b² ≤ a²`, `out_of_lt_lt` with
  `a² ≤ 2b²`, `out_of_lt_le`), with `one_sub_eq_decide` turning `1 ∸ z` into the decision of `z = 0`.
  Done also: `SimNonnegCode.lean` — the expression is computable. `evaluates_expr` composes the
  four parts with `Evaluates.areg/lit/sub/mul` into `Evaluates (expr …) … (out …)` (so `CheapAt`
  and `Below` come for free), and `reaches_expr` runs the verified compiler
  (`Evaluates.exec_assignA`, the public entry point for `sound_gen`) to get the block
  `(expr …).assignA a td ta` with its `Exec`, value and cost bound.
  Done also: `SimHalfTest.lean` — **M1 complete**. `out_half` : the verdict formula on the scaled
  parts `2aₚ, 2aₙ + 2ᵏ, 2bₚ, 2bₙ` is `Amp.halfTest` of the amplitude with parts `aₚ − aₙ`, `bₚ − bₙ`
  (a `push_cast; ring` identity). `reaches_halfTest` : the code `halfCode` (`pot := 1`; `scale pot kk u`
  gives `2ᵏ`; `u := an·2`; `addA u pot` gives `N`; the verdict block `assignA` on the expression with
  inlined `ap·2, u, bp·2, bn·2`) reaches `o = if halfTest … then 1 else 0` within `halfCost`.
  So the whole threshold — signed parts, add, mul, scale, compare, formula, machine code — is proven.
  M2 in progress: `SimAlign.lean` proves the two pieces the amplitude accumulator needs before
  adding: `reaches_twoPow` (`p := 2^r` as `aset` + `scale`) and `reaches_max`
  (`t1 := k ∸ k'`, `t2 := k' ∸ k`, `m := k' + t1 = max k k'`, the common exponent of
  `AmpArith.add_eq`). Note from the high-level route: `CryptoConsistency.CircuitToMachine` already
  has `readEntry` (with `den_readEntry`, `named_words`), `applyGates`/`undoGates` (`issue`, with
  `appliesOn_applyGates`) and `describeAndRun`/`exists_decider` (a *quantum* decider); the missing
  exact-classical evaluation can therefore reuse the reader/describer, with `Code.assembleWith` /
  `Code.Exec.runs` as the bridge for the arithmetic blocks.
  Done also: `SimScaleList.lean` — `reaches_scaleList`: for a list `rs` of address registers and a
  factor register `p`, every `r ∈ rs` becomes `r * p` in place (copy to `tmp`, then `mul r tmp p`),
  by induction on the list, with `p` and everything outside `rs ∪ {tmp}` untouched; the write set
  `write rs tmp` is a set-builder so membership lemmas (`sub_addr`, `sub_tmp`, `write_cons`,
  `not_mem`) serve in place of `write_set`.
  Done also: `SimAddList.lean` — `reaches_addList`: for a list of register pairs `xys`, each
  `x := x + y` in place (one `addA` per pair), by induction, with the `y`s untouched and a `foldr`
  step bound. This replaces the four `addParts` calls (which copy into fresh registers) by an
  in-place accumulation.
  Done also: `SimAddAmp.lean` — **the branch-free `Amp.add` at the machine level**:
  `reaches_addAmp` runs `maxCode k k' t1 t2 k` (the max lands in `k`), `twoPow p1 t2 u`,
  `twoPow p2 t1 u`, `scaleList xs p1 tmp`, `scaleList ys p2 tmp`, `addList (xs.zip ys)` and
  reaches `k = max K K'`, `x = x₀ · 2^(k'∸k) + y₀ · 2^(k∸k')` for each pair of parts, and the scaled
  `y`s — the machine form of `AmpArith.add_eq`. The write set is `ws (regs ++ xs ++ ys)` (a
  set-builder with inclusion lemmas `incMax/incPow/incScale/incAdd`, `ws_append`), and values are
  read across stages through cumulative agreements (`hA13`, `hA14`, `hA16`) on the scratch registers.
  M3 started: `PathDfs.lean` — the pure core of the depth-first sum. A `Frame` is one level of
  the path tree (gate `g`, remaining gates `gs`, state `b`, successors `todo`, sum `acc`);
  `rem` is a frame's remaining value, `resume` the invariant (what the root evaluates to if the
  top's remaining part evaluates to `x`), `Walk` the four steps (`done`, `push`, `leaf`, `pop`),
  and `dfs_correct`/`dfs_root` prove that any walk from a fresh root frame ends with `pathAmp`.
  Each step has its invariant lemma (`resume_push`, `resume_leaf`, `resume_pop`), so the machine's
  loop can mirror them one by one.
  Done also, the arithmetic the walk needs: `SimAccum.lean` (`addProducts`/`accum`:
  `out := ∑ aᵢ·bᵢ` from `mulAdd`s, by induction, inputs untouched) and `SimMulAmp.lean` — the exact
  `Amp.mul` at the machine level: `mulAmp` runs eight `accum`s (one per output part, the index
  lists `prods 0 … 7` giving the products of parts, with doubled terms twice) and `ko := k + k'`;
  `reaches_mulAmp` gives each `o i = sumAt C (terms (prods i) x y)` and `ko = K + K'`, and
  `mul_parts` is the `push_cast; ring` identity showing those parts are `Amp.mul` of the parts.
  So the machine now has `addAmp`, `mulAmp`, `halfTest` — the full exact amplitude algebra.
  Done also: `SimGateTable.lean` — the gate entries as table data: `entry g u v` for
  `u, v < 2^k` equals `gateAmp g` on the bit vectors of `u, v` (`entry_eq`, by `decide`); `ampOf`
  builds an amplitude from nonnegative parts and `partsOf` takes them (`ampOf_partsOf`); every part
  of every entry is `0` or `1` and the exponent at most `1` (`partsOf_entry_le`, `entry_k_le`);
  `placedAmp_eq` reads a placed gate's entry off the table by the picked bits. This is the content
  of the read-only table the walk consults.
  Done also: `SimPick.lean` — basis states as one word per bit (`HoldsBits C A x`:
  `mem[A + i] = bitW x[i]`), and `pickCode k q A u d a t`: for each wire `j < k` (its index in the
  address register `q j`) it computes `t := A + q j`, loads `d := mem[t]`, `a := d`, and
  `u := u + 2^j · a`; `reaches_pick` shows `u` ends as `(pick q' x).toNat` with
  `q' j = ⟨C.aregs (q j), _⟩`. Pure support: `pick_toNat` (`(pick q x).toNat` is the weighted
  bit sum, via `Nat.ofBits_succ`), `wires_sum`/`mem_wires`. The write sets `scratch`/`ws` exclude
  memory, and the memory, `A`, and the wire registers are carried through the stages by
  agreements over the exact per-stage write sets.
  Done also: `SimRom.lean` — `writeList ps` writes a list of `(address, word)` pairs with one
  `st` each and `reaches_writeList` shows every listed address ends with its word (addresses
  distinct); the gate tables will be ROM written this way. `SimAgree.lean` — `AgreeOff` as
  arithmetic: `eqb a b = 1 ∸ ((a ∸ b) + (b ∸ a))` is `[a = b]`, `neb = 1 ∸ eqb`,
  `skipb k q i = 1 ∸ ∏_j (1 ∸ eqb i (q j))` is `[i is a wire]`, and
  `diff w k q bX bY = ∑_{i<w} neb (bX i) (bY i) · (1 ∸ skipb k q i)` counts the differing bits
  off the wires; `diff_eq_zero_iff` and `agreeOff_iff_diff` show the count vanishes exactly on
  `AgreeOff` (bits as `toNat`).
  Done also: `SimFlags.lean` — the four straight-line pieces the comparison loop is built from,
  each a `Reaches` with its inputs untouched: `eqFlag` (`e := [x = y]` = `eqb`, through
  `u1 := x ∸ y`, `u2 := y ∸ x`, `u1 := u1 + u2`, `e := 1 ∸ u1`), `neqCode` (`n := [x ≠ y]`),
  `skipCode` (`sk := [i is one of the wires q 0 … q (k-1)]` = `skipSumOf`, by the fold
  `skipFrom` adding `[i = q j]` into a sum and clamping with two complements), and `bitCode`
  (`a := mem[A + i]`). Write sets `wsA` (address registers + temporaries) and `wsD` (one data
  register more); no memory is written. `skipSum_eq` shows the clamped sum is `skipb`.
  Done also: `SimDiff.lean`/`SimDiffLoop.lean` — **the comparison count on the machine**:
  `diffRound` (read the two bits, compare, test the wire flag, multiply, add, advance) is a
  `Reaches` with `reaches_diffRound` (`i = I + 1`, `d = D + [bX I ≠ bY I] · (1 - skipb)`), and
  `reaches_diffLoop` runs it `w` times (`while i ≠ w`) with the invariant
  `d = D + ∑_{t<position} term t`, reaching `d = D + diff w k q bX bY`; `reaches_diff` clears
  the accumulator first. All with explicit write sets, no memory writes, and the standard
  axioms only. `SimEntry.lean` proves the selection at the algebraic level:
  `placedAmp_selected` — multiplying the table's parts and exponent by the flag `1 ∸ diff`
  gives exactly `placedAmp p x y` (the flag is `1` iff `diff = 0`, i.e. iff the words agree off
  the wires). `SimEntryCode.lean` reads the nine table words on the machine: `selFrom` loads
  `mem[t]`, moves it to an address register, multiplies by the flag and stores into the `i`-th
  part (the ninth word is the exponent), advancing `t`; `reaches_selFrom` gives every output
  `= word · F`, the final `t`, the untouched flag, the untouched memory, and a step bound
  `n · R` with the per-word cost under `R`. `SimEntryBridge.lean` then shows the assembled
  amplitude is the entry: `ampOf_selected` gives `ampOf (outputs) = placedAmp p x y` when the
  nine words are the entry's parts and exponent and the flag is `1 ∸ diff`. `SimEntryAddr.lean`
  computes the table address on the machine: `entryAddr` does `t1 := u·P`, `t1 := t1 + v`,
  `t2 := t1·9`, `EB := EB + t2`, and `reaches_entryAddr` gives
  `EB = TB + (U·P + V)·9` with its cost. `SimEntryRead.lean` composes the flag with the read:
  `entryRead` does `t := EB`, `f := 1 ∸ d`, `selFrom`, and `reaches_entryRead` gives
  `p i = word i · (1 ∸ d)` for the nine words at `EB`, the read pointer `EB + 9`, the flag, the
  untouched count and memory, and the step bound. (`reaches_selFrom` was refactored to carry the
  base `TB` separately from the machine bound `T`, so its cost is `9 · selWordCost`.)
  `SimEntryLookup.lean` composes the address with the read: `entryLookup` does `EB := TB`,
  `entryAddr`, `entryRead`, and `reaches_entryLookup` gives `p i = word i · (1 ∸ d)` for the nine
  words at `TB + (U·P + V)·9`, the final address, untouched memory and the total step bound.
  Next: composing the two `pick`s and the comparison count with `entryLookup` (the full entry
  oracle); then the stack loop (`push`/`leaf`/`pop`) with `mulAmp`/`addAmp`, M4, M5, M6.

  - **M1 followup (done)** — `SimPickBoth.lean` carries the composed
    `pickBoth k q XA YA uX uY d a t td ta := .seq (pickCode (XA, uX)) (pickCode (YA, uY))`,
    the combined write set `wsBoth` (data `d`, both accumulators `uX, uY`, address
    scratches `a, t`, no memory, in explicit-insert address form so each cell reduces
    to a flat disjunction), `ws_le_wsBoth_X`, `_Y` (source 4 disjuncts → target 5
    disjuncts by `rcases` + manual term construction), and a custom `keepD_pick` that
    extracts `D'.aregs x = C'.aregs x` directly from `Agree (Envelope.Pick.ws …).cells`.
    The `reaches_pickBoth` theorem is fully encoded in `Code.Exec.seq` form, proving
    both `D₂.aregs uX = (pick q x).toNat` and `D₂.aregs uY = (pick q y).toNat`, the
    time bound `≤ (1 + k·R) + (1 + k·R)`, and the `HoldsBits` and `D₁.aregs` carries
    between the two picks. The bridge between `pick2`'s output form
    `Crypto.pick (... D₁.aregs (q ↑j) ...) y` and the desired
    `Crypto.pick (... C.aregs (q ↑j) ...) y` uses `Fin.ext` (which lifts
    `val`-equality to `Fin`-equality) on `hqD₁ j (Fin.isLt j)`, then chains the
    resulting pick-`BitVec`-equality through `congrArg BitVec.toNat` and `Eq.trans`
    with `hD₂`. File is now clean: `0 issues, 0 sorryAx`; depends only on
    `[propext, Classical.choice, Quot.sound]`.
- **M1 followup fix (done)** — `SimDiff.lean` line 73 unqualified `cells_mono` was
    ambiguous once `Envelope.Pick.cells_mono` (the same signature, an exact copy in
    `SimPick.lean:114`) became visible. The file opens both `Envelope.Pick` and
    `Envelope.Flags`, so the unqualified `cells_mono (fun _ h => Set.mem_insert_of_mem dl h) (fun _ h => h) (fun _ h => h) hc`
    was failing with `Ambiguous term cells_mono`. Fix: qualify it as
    `Envelope.Flags.cells_mono` to disambiguate. Compiles clean (`0 issues, 0 sorryAx`,
    depends only on `[propext, Classical.choice, Quot.sound]`).
    **Full regression check after both fix and bridge closure is green**:
    `BqpLandscape`, `AmpArith`, `PathSum`, `AmpPath`, `AmpBound`, `AmpProb`, `Target`,
    `AmpPathCheck`, `SimToy`, `SimChain`, `SimArith`, `SimSigned`, `SimParts`,
    `SimScale`, `SimBool`, `SimNonneg`, `SimNonnegCode`, `SimHalfTest`, `SimAlign`,
    `SimScaleList`, `SimAddList`, `SimAddAmp`, `PathDfs`, `SimAccum`, `SimMulAmp`,
    `SimGateTable`, `SimPick`, `SimRom`, `SimAgree`, `SimFlags`,
    `SimDiff`, `SimDiffLoop`, `SimEntry`, `SimEntryCode`, `SimEntryBridge`,
    `SimEntryAddr`, `SimEntryRead`, `SimEntryLookup`, `SimPickBoth`, and `PathDfsLoop`
    all compile clean with `-DautoImplicit=false -DwarningAsError=true` and no `sorryAx`.
- **M3 first piece (done)** — `PathDfsLoop.lean` carries:
    * **Frame slot layout** (`slotGi`, `slotAddr`, `slotSize = 10`,
      `slotAddr_mono`, `slotAddr_lt_slotSize`, `slotAddr_succ`,
      `slotAddr_nextFrame`, `slotAddr_injective`).
    * **Base case** (`doneCode = Code.skip`, `reaches_done` proving
      `C.extends.to.doneCode D ∧ cost = 0`).
    * **Push `Code` definition** (`pushCode` as `List.foldr` over nine
      `acopy` writes + one `aadd stkPtr` bump — registers `fgi /
      fbAddr / ftodoCount / ftodoBase / faccAp / faccAn / faccBp /
      faccBn / fk / stkPtr` are the fixed top-frame working register
      convention).
    * **Closed-form walk bound placeholder** (`walkSteps m gateCount
      stepsPerOp = gateCount * (2^m + 1) * stepsPerOp`, with
      `walkSteps_self_le` as the trivially-closed envelope).

    Compiles clean (`0 issues`, `0 sorryAx`; axiom baseline
    `[propext, Classical.choice, Quot.sound]`). Walk-op `Code`
    definitions now complete for `doneCode` / `pushCode` /
    `popCode` / `leafCode` (the third landed in `50331a6`); walk-op
    `WriteSet` definitions now complete for all four:
    `pushWrite` (`a77b563`, 9 persistence cells + stkPtr register),
    `popWrite` (`718eb80`, 5 result-block cells + stkPtr register),
    `leafWrite` (`5af5535`, faccAp + ftodoCount registers). Per-op
    cell-membership lemmas parameterised: `pushWrite_mem_off`
    (`721ccf6`, single disjunction-form lemma covers all 9 push
    persistence cells), `popWrite_mem_idx` (`ed91f67`, single
    disjunction-form lemma covers all 5 pop result-block cells);
    plus individual register-side lemmas
    `pushWrite_stkAddr_mem` / `leafWrite_faccAp_mem` /
    `leafWrite_ftodoCount_mem` / `popWrite_stkPtr_mem`. Bound
    arithmetic on `walkSteps` is now complete
    (`walkSteps_self_le` + zero-trivials `walkSteps_zero_g` /
    `walkSteps_zero_s` + monotone-in-each-cost-factor
    `walkSteps_mono_s` / `walkSteps_mono_m` / `walkSteps_mono_g`),
    sufficient for the future step-bound assembly in
    `reaches_pathWalk`.

    The remaining M3 sub-pieces are: `reaches_push` /
    `reaches_pop` / `reaches_leaf` (per-operation `Reaches`
    proofs lifting `PathDfs.lean`'s `resume_push` /
    `resume_pop` / `resume_leaf` through the atom-level
    operations); the `walkLoop` outer orchestrator
    (`Code.while`/`.whileNot` with all four shapes); and the
    `reaches_pathWalk` main theorem. Each is multi-piece.
- **M2**: reading the gate list from the description words.
- **M3**: the depth-first sum with an explicit stack; one bounded loop whose count is at most
  `2 ^ poly`.
- **M4**: `Returns`: the statement returns `[exactVerdict (C n) x]`.
- **M5**: composition with `Describer`.
- **M6**: `ExactSim` from `TM2.PolySpaceStr`; the inclusion is then `machine_bqp_subset_pspace`.

## 5. What has been run

`SimChain.lean`: `countdown_holds_runs` (the run keeps `HoldsString []`, using `Exec.agree` on a
single-address write set), `empty_polySpaceStr`, and `empty_tm2PolySpaceStr`, compiled with
warnings as errors and no `sorry`.

`SimArith.lean`: `reaches_mul`, `reaches_subPos`; the lessons are that a macro's soundness lemma
is about `Macro.subA … |>.body` (not `Macro.sub …`), that the value of an operand in the store
after a register write needs `eval_update`, and that costs are the macros' own.

`SimSigned.lean`: `reaches_mulParts`. Lessons: `Reaches.seq`'s continuation does not receive a bound
on the first segment's steps, so stages are composed by unpacking `Reaches` into `Exec` and pairing
`Exec.seq` with the summed bounds; the `Exec` nesting must mirror the code's own association; and
`write_set` proves the write-set inclusions.

`SimParts.lean`: `reaches_addParts`. Lessons: atom steps must be `Exec.atom` steps (so their end
store is definitional and the next stage's start store is known); a copy's steps are `1 + awt V`;
macro costs are opaque until `Macro.cost` and `Macro.addSteps` are unfolded; and unused cost
hypotheses are linter errors, so the statement carries only the bounds the proof uses.

`SimDiff.lean`/`SimDiffLoop.lean`: the comparison loop. Lessons: a definition's *body* is not
visible from another module unless it is `@[expose]` (a plain `public def` is opaque through
`public import`, so `apartFrom x L` could not be applied and `#print` said `<not imported>`);
the postcondition binder of `Reaches` must not reuse the name of a theorem parameter (`fun D n =>`
shadowed the register `n` inside the cost expression); a `whileNot` round's budget must also pay
the test steps — the loop bound is `w * (R + 2) + 1` when a round is `≤ R`; `omega` cannot see
`(j+1)*(R+2)`, so `rw [Nat.add_mul, one_mul]` and `Nat.add_le_add` first; `Nat.mul_le_mul` with
metavariable operands needs its arguments spelled out; and the accumulator's value has to be
transported through the trailing `i := i + 1` (`keepAddr` on the stage's write set) before it can
be reported.

`SimEntryCode.lean`: reading the table. Lessons: generalizing the induction over the *value*
parameter (`induction n generalizing s C T`) is what lets the tail start at `T + 1`; hypotheses
of the theorem that mention a generalized parameter become IH arguments, so the IH's `hFc`,
`hvalc`, `hpc` arrive at `T + 1` and need a one-line lifting lemma (`cheap_succ`); a macro
lemma's store is an implicit of the theorem, so when the stage does not start at the outer
store pass `(C := …)` explicitly (otherwise `Exec.agree` is about the wrong pair of stores);
`keepAddr`'s inequality is `x ≠ c` — read the goal's operand first and use `Ne.symm` when the
hypothesis is the other way; a `WriteSet.addr` has no memory cells, which `simp` proves, while
`wsD` needs `notMemD`; `List.append` reduces definitionally to `cons`, so `[t, a] ++ l` is the
list `t :: a :: l` — rewrite `hL` in the *goal* to lengthen a tail list, not in the hypothesis;
and the per-word cost differs only through `T`, so the loop takes a uniform `R` with
`hR : ∀ i < n, selWordCost … (T + i) … ≤ R` rather than trying to telescope the varying costs.

`SimEntryBridge.lean`/`SimEntryAddr.lean`: the bridge and the address. Lessons: after
`simp only [ampOf, Amp.mk.injEq]` the five field goals can be closed by the `rw` with the value
equations alone (both sides become syntactically equal), so a following `push_cast; ring` errors
"no goals to be solved"; `reaches_addA`'s `hN` is about `B` only, not `A + B`; in
`addA c (.reg x)` the `hb` branch `r = c` asks for `x ≠ c` (the register appears on the *left*
of the goal), so read the goal rather than reusing the `c ≠ x` hypothesis; and a `max` bound
gives its component by `le_max_left`, not by `omega` on a `max` term.

`SimEntryRead.lean`: the flag and the read. Lessons: a base address and the machine's time bound
must be *separate* parameters of a read lemma — sharing one made the tail of the induction start
at `T+1` and forced a `Cheap`-lifting detour (and `selWordCost` then wrongly varied with the
base); `BitVec.isLt` gives `Cheap T x` by `Or.inr` for *any* `T`, so the table words need no
`Cheap` hypotheses at all (only the `≤ N` ones), and a product with a `0`/`1` flag is `< 2^64`
by `Nat.mul_le_mul_left`; `List.mem_map.1` gives `p j = d` (not `d = p j`), so match the
membership proof's orientation to the `≠` hypothesis.

`SimEntryLookup.lean`: address plus read. Lessons: `reaches_entryAddr` still wants the plain
bound `U·P + V ≤ N` in addition to the `max` one — derive it with `le_max_left`/`le_max_right`;
`wsA_le_wsD` lives in `Envelope.Diff`, not in the `Flags` namespace, so qualify it from other
modules; `entryRead`'s cost mentions the *value* `T0` (not the store's register), so the
composed cost already contains `awt (TB + (U·P+V)·9)`; a membership in `[..] ++ l` is not
unfolded by `List.mem_cons` alone — build it with `List.mem_append.mpr (Or.inl (by simp))`; and
`reaches_entryRead`'s memory post is a function equality, so read it with `congrFun`.

`SimFlags.lean`: the flag pieces. Lessons: `Exec.seq`'s step witness must follow the code's
nesting *and* association (`m₃ + (m₄ + m₅)` for `a ;; (b ;; c)`); `rw [x]` errors with "simp made
no progress" when its pattern is absent — check which side already has the requested form;
`obtain ⟨…, rfl⟩ := h` on `∃ j, … ∧ i = q j` eliminates `i` — keep the equation and `rw` it;
`wsA_sub`'s list arguments are implicit, so pass `(L := …) (L' := …)` or `simp` gets an unknown
target; a right-associated conjunction `a ∧ b ∧ c ∧ d ∧ e` projects as `.2.2.2.2.1` for `d` and
`.2.2.2.2.2` for `e`; after `induction … generalizing s C` the IH takes only the `s`- and `C`-
dependent hypotheses; and a `Reaches`'s postcondition is relative to *its own* start store —
compose through the intermediate store (`hq5 … |>.trans hqD …`).

`SimAgree.lean`/`SimRom.lean`: the count and the ROM. Lessons: `by` is a keyword — never name a
parameter `by`; `omega` does not see through `1 - ((a ∸ b) + (b ∸ a)) = 1 ↔ a = b` — case on
`a < b` and feed it the two `sub`s as equations; `Finset.sum_eq_zero_iff`/`prod_eq_zero_iff` take
no nonneg hypothesis here, and `∃ a ∈ range k, …` needs `simp only [Finset.mem_range]`, not `rw`;
`Bool.toNat_inj` is private upstream — restate it as `toNat_inj`; `rw [skipb]` unfolds a def but
`unfold` + `omega` is simpler for `≤ 1` facts; `writeList`'s induction must generalize the store
(the head write comes first, the tail runs from the new store); and `WritesInside` for `st` is
`show (.mem, a) ∈ cellsOf …; exact ⟨(a, v), by simp, rfl⟩`.

`SimPick.lean`: reading the wires. Lessons: private upstream lemmas (`BitVec.toNat_ofFnLE`,
`Nat.ofBits_succ`) need a plain `import` of their module in a `module` file (`public import` of
your own chain does not re-export them); `Macro.mulAdd … td ta` is a `Code`, not a `Macro`, so its
cost is the constant `11 + 17 · (min T N / 2^64)` of `reaches_mulAdd`; `ld d b` loads `mem[b]`
(`aget` only moves an address into a word); `Exec.seq` must mirror the code's own nesting — one
`.seq` per constructor — and the step witness its association; `rcases h with rfl` on `r ∈ {u, a, t}`
substitutes the *parameter*, so prove set inclusions by `simp only [Set.mem_insert_iff, …]; tauto`
instead; `induction … generalizing C` reorders the store-dependent hypotheses into the IH and
leaves the others fixed; and a `let`-bound store is fine as an `Exec`'s end store.

`SimGateTable.lean`: the gate tables. Lessons: `cases g <;> decide` settles each gate's whole
finite table (the `Amp` equality is decidable through `Amp.decEq`, `BitVec.ofNat`, `^^^`, `k`
up to `3`); `omega` knows `Int.toNat`, so `i.toNat - (-i).toNat = i` is one line; and `simp only`
may already close a structure equality by eta — do not follow it with `ext`.

`SimMulAmp.lean`/`SimAccum.lean`: the product. Lessons: state register families as functions
`x y o : ℕ → ℕ` (part index → register) and the product lists as index pairs `prods i` — the code
is a fold over `List.range 8` and the hypotheses are `∀ i < 8`; `prods_lt` is best proved by
`decide` per index (`simp` leaves pair equalities for `omega`); `List.mem_map.1` gives `o a = o i`
(not a `rfl` pattern) — use `e.symm`; an accumulator that adds to a register is more reusable than
one that zeroes it (`addProducts` then `accum`); and a `∏`-style bound `(ts i).length ≤ L` needs
`Nat.mul_le_mul_right` before `omega`.

`PathDfs.lean`: the depth-first core. Lessons: an inductive named like its namespace is rejected
(`Dfs.Dfs`) — name the relation `Walk`; a `match stack with …` invariant is better as a `def Inv`
so `simp only [Inv] at h` reduces it, and a `show` states the unfolded goal for `rw`; `pathAmp [] v b`
does not reduce by `rfl` here — use `simp only [pathAmp]`; `rw [← h]` (not `rw [h]`) turns a literal
back into a projection; and theorems without `public` come out `_private` and are unusable from
other files — mark every lemma `public` from the start.

`SimAddAmp.lean`: composing the addition. Lessons: `rcases h with h | h` splits a set union
directly (`Set.mem_union` takes the element first, so `.1 h` is wrong); `rw` cannot start on a goal
with a metavariable store — give the store via an equation whose left side mentions it; a `let`-free
statement with literal register lists plus an `apartFrom` predicate keeps the ~25 distinctness
hypotheses usable as `hxsfree x hx r (by simp)` and `hxsfree x hx x hmem rfl`; `reaches_scaleList`'s
postcondition is relative to *its own* start store, so chain with the earlier equations
(`rw [hysD5, hyD4]`) rather than expecting the initial store; and an error in an early `have` makes
the rest of a big proof time out — fix the first error first.

`SimAddList.lean`: adding a list in place. Lessons: `induction … with | cons (x, y) rest ih` does
not destructure the head — use `| cons h rest ih` and `obtain ⟨x, y⟩ := h`; the IH's "rest × rest"
hypothesis must be built from the full one with `List.mem_cons_of_mem` on both arguments (a single
`hrest` only restricts the first); `cost` as a `foldr` needs `simp only [cost, List.foldr_cons] at
hm ⊢` before `omega`; and again avoid `e ▸ …` — use `rw [← e]` inside a `by`.

`SimScaleList.lean`: scaling a list in place. Lessons: state an induction over a list as an
auxiliary `have main : ∀ rs C, …` and `intro rs` before `induction rs`, so the IH takes the store
and all its hypotheses in a fixed order (`induction … generalizing C` reorders the store-dependent
hypotheses and the call becomes guesswork); `List.length_cons` leaves `(n + 1) * X`, which `omega`
cannot use — `rw [Nat.add_mul, one_mul]` first; a list-indexed write set is easiest as a set-builder
with explicit membership lemmas; `Set.mem_insert_self` does not exist here (use
`Set.mem_insert_iff.2 (Or.inl rfl)`); and a pair equality is taken apart with `congrArg Prod.snd`,
not `▸`.

`SimAlign.lean`: the exponent alignment. Lessons: keep the step of a bare `acopy` as a named
`let m3 := Atom.steps …` with its equation (`1 + awt K'`), since `Atom.steps` is definitional in
the store's *value*, not the numeral; the `keep` direction is `x ≠ c` (read index first) again; and
`max K K' = K' + (K ∸ K')` is what the machine computes (omega closes the bridge).

`SimHalfTest.lean`: the threshold on the machine. Lessons: `Evaluates.areg`'s value is
`C.aregs r` definitionally — to read it as a known `V` use `Evaluates.cast` along `D.aregs r = V`,
never a defeq fight; `omega` again does not see `r ∈ Set.Ici ta` (add `ta ≤ r`); `Function.update_of_ne`
takes the *read* index first (`ap ≠ pot`, not its symmetric form); `simp only [.., scaleWrite]` reports
`scaleWrite` unused because `simp` unfolds abbreviations by default; unifying an `abbrev` (`halfExpr`)
against `expr` burns heartbeats — state the block syntactically (`reaches_exprE`) and raise
`maxHeartbeats` if needed; and `write_set` proves `scaleWrite ≤ halfWrite` directly.

`SimNonnegCode.lean`: the verdict is computable. Lessons: `Evaluates` is `Crypto.Asm.Arith.Evaluates`;
`sound_gen` is *not* public — the public entry is `Evaluates.exec_assignA` (and `exec_toD`), which
takes `Evaluates` and yields the block `e.assignA` with `Exec`, value and cost; `expr` must be built
with `mkSub`/`mkMul` (the constructors the `Evaluates` lemmas produce) so the computed `Evaluates`
type matches it definitionally, and then `expr_eval` needs `Arith.eval_mkSub`/`eval_mkMul` in its
simp set; `Evaluates.mul` asks for `Cheap T (v*v')` and `v*v' ≤ M`, and for products of 0/1 flags the
chain is `≤ 1 ≤ M ≤ T`.

`SimNonneg.lean`: the verdict formula. Lessons: inside `namespace Envelope.*` the name `Arith`
resolves to `Envelope.Arith`, so spell the expression type `Crypto.Asm.Arith` (and import
`Crypto.Asm.ArithSound` — `SimArith` does not bring `Arith`); `if_pos`/`if_neg` are deprecated in
favour of `ite_eq_left`/`ite_eq_right`; in the case lemmas `generalize` the square
`(r - q) * (r - q)` to an atom so `omega` sees a linear goal, and supply the atoms' positivity
(`A > 0`) separately from the product; a `omega` after a `simp` that already closed the goal is a
"no goals" error.

`SimBool.lean`: the Boolean flags. Lessons: `omega` sees through `Nat.sub` but not through
products, so bounds like `X * Y ≤ 1` need an explicit `Nat.mul_le_mul_right` chain; `Cheap T v` for
a product needs its own hypothesis; `Exec.enlarge` is overloaded with `Block.Exec.enlarge` (dot
notation can pick the subset form), so state the write-set inclusions as `have` first; and a
`simpa` that closes the goal outright is a linter error under warnings-as-errors.

`SimScale.lean`: `reaches_scale`. Lessons: `omega` cannot see through `(i + 1) * R` — distribute
with `Nat.add_mul` and `one_mul` so the goal is `i * R + R` and close it with `Nat.add_le_add`;
`awt`-dependent cost arithmetic next to a loop invariant is fragile, so the per-round cost is a
parameter `R` (the caller bounds it once by `awt_mono`), not a concrete expression; a `show` of the
atom's effect fails until `Operand.eval_lit` is unfolded (the literal's word is not definitional);
and the loop's exit receives the invariant at `i = K` with the terminator's `t.size` still opaque,
so rewrite it (`Test.size = 1`) before `omega`.

`SimToy.lean`: one small program in the structured assembly (a parameter counted down to zero),
proved by hand with `Code.Reaches.whileNot`, lifted with `Code.Exec.runs`, and certified with
`Code.within_of_long`. It compiles with warnings as errors and no `sorry`. It shows the semantic
half of the low-level route works in practice: a loop invariant, a step count, and the space
certificate. It is not part of the simulator.

## ECDLP / HECDLP direction (parallel development arc)

Beyond the `Machine.BQP ⊆ Machine.PSPACE` / `Envelope.ExactSim`
arc, this repo has a parallel documentation-only arc on the
hyperelliptic / elliptic-curve discrete-log problem family.
Five files in `/-! ... -/` doc-only form (no proven Lean code
beyond Type signatures in comments):

* `ECDLP_Prime.lean` — genus 1 elliptic curve DLP. Short-
  Weierstrass form `y² = x³ + a·x + b` over `F_p`, discriminant
  `Δ ≠ 0` non-singular, Pollard-rho `O(√p)` floor, curve
  catalogue (secp256k1, Curve25519, P-256, BrainpoolP256).
* `ECDLP_CDH.lean` — Computational Diffie-Hellman on `E(F_p)`.
  The "Diffie-Hellman inversion" problem. `CDH ⪯ ECDLP` trivial;
  the converse is the Gap-DH conjecture.
* `ECDLP_DDH.lean` — Decisional Diffie-Hellman on `E(F_p)`.
  Hardness hierarchy: `DDH ⪯ CDH ⪯ ECDLP`. The converse
  `DDH ⪰ ECDLP` is **provably false in general** per Shoup
  1997 — pairing-friendly curves (BN254, BLS12-381) break DDH.
  Standard Weierstrass curves are not pairing-friendly.
* `HECDLP.lean` — genus 2..5 hyperelliptic curve DLP on `F_p`.
  Index-calculus surface (Semaev / Thériault / Gaudry-Diem).
  Current records (per `triage_hec.md`) show same-field
  collectors at-or-above rho across the v3 arms; the only
  sub-rho is plane-quartic N4 on GHS-weak.
* `HECDLP_Cover.lean` — cover-splitting theorem statement on
  `J(C)(F_q)`. `J(C) ~ J(C') × Prym(f)` (Poincaré reducibility).
  When `G ⊂ J(C)(F_q)` is prime-order, `G` reduces to a
  prime-order subgroup of either `J(C')` or `Prym(f)`. The
  dimension-lowering route is documented in
  `hecdlp_covers_genus2-5.md`.

All five build clean (`exit 0`, `0 issues`, `0 sorryAx`) — they're
doc-only and have no Lean imports. The actual formalization
(Weierstrass group operation, Mumford representation, Cantor group
law, Prym splitting) is queued behind Mathlib4's
`Mathlib.AlgebraicGeometry.EllipticCurve.*` becoming accessible
to the local `formal-math/lattices` checkout.

## 6. Honest estimate

Weeks to months of focused work, in this order of magnitude: the interpreter cited above is one
file of a directory of many. Nothing here advances `Machine.BQP ⊆ Machine.P`, which stays open.

# Envelope Simulator — Lean 4 formalization

This repository tracks the ECDLP-envelope simulator, the formalization
work toward `Machine.BQP ⊆ Machine.PSPACE`. The full chain concludes at
`Envelope.ExactSim : TM2.PolySpaceStr (fun _ => [])`, after which
`Target.lean::machine_bqp_subset_pspace` (in the upstream lattices
package) closes the inclusion.

This is **not** a fork of `anthropics/formal-math`. It is a lab-internal
Lean source tree — the `Sim*` and `PathDfsLoop` files are local-only
sources added on top of the upstream lattice theorems (which already
close `Machine.BQP = TM2.BQP` and `Machine.PSPACE = TM2.PSPACE`).

## Build

```
LATTICES=/path/to/formal-math/lattices sh /path/to/this-repo/build.sh
```

The `build.sh` script iterates the formalization files in dependency
order, type-checking each under `-DautoImplicit=false
-DwarningAsError=true` and rejecting any `sorry`/`sorryAx`. The
formal-math checkout must already be `lake build`-clean.

The full 39-file dependency chain rebuilds green at this head:

```
BqpLandscape, AmpArith, PathSum, AmpPath, AmpBound, AmpProb, Target,
AmpPathCheck, SimToy, SimChain, SimArith, SimSigned, SimParts, SimScale,
SimBool, SimNonneg, SimNonnegCode, SimHalfTest, SimAlign, SimScaleList,
SimAddList, SimAddAmp, PathDfs, SimAccum, SimMulAmp, SimGateTable, SimPick,
SimRom, SimAgree, SimFlags, SimDiff, SimDiffLoop, SimEntry, SimEntryCode,
SimEntryBridge, SimEntryAddr, SimEntryRead, SimEntryLookup, SimPickBoth,
PathDfsLoop
```

All compile clean (`0 issues`, `0 sorryAx`). Baseline axiom set only:
`[propext, Classical.choice, Quot.sound]`.

## Layout

`Sim*` files (`SimChain.lean` through `SimEntryLookup.lean`,
`SimPickBoth.lean`): the per-operation `Code.Exec.Reaches` theorems that
compose into the simulator. Each `Sim*` file proves that running
`simCode …` (the `Code Empty Empty` carrying that operation's logic)
on a starting `Store C` reaches a target store `Store D` carrying the
operation's specification, with an explicit step bound.

`PathDfs.lean`: the data-functional core. `Frame m` is one level of the
gate tree (gate, gates remaining, current basis state, successor todo,
accumulated amplitude). `Walk v stack r : Prop` enumerates the four
inductive shapes (`done`, `push`, `leaf`, `pop`) of a depth-first walk.
`dfs_correct` proves any walk from a fresh root frame ends with the
root's full path amplitude.

`PathDfsLoop.lean` (M3 first piece): the machine-level scaffolding.
- Frame slot layout (`slotGi`--`slotK`, `slotAddr`, `slotSize = 10`,
  four slot-arithmetic lemmas).
- `doneCode = Code.skip` with `reaches_done`.
- `pushCode` (`List.foldr` over 9 `.acopy` writes + 1 `.aadd stkPtr` bump).
- `pushWrite` `WriteSet` definition (the cells/registers pushCode
  writes) plus `pushWrite_stkAddr_mem`.
- `walkSteps m gateCount stepsPerOp` placeholder walk-step bound with
  the trivially-closed `walkSteps_self_le` envelope.

## M2–M6 roadmap

See `SIMULATOR-PLAN.md` for the per-milestone detail. Summary:

- **M0** (done, low-level): `SimChain.lean` — `countdown_holds_runs` to
  `TM2.PolySpaceStr (fun _ => [])`.
- **M1** (done, threshold): `SimHalfTest.lean` — `reaches_halfTest`
  with the `Amp.halfTest` boolean decision.
- **M2** (done, amplitude algebra): `SimAddAmp.lean` /
  `SimMulAmp.lean` / `SimAccum.lean` — the exact amplitude arithmetic
  layers.
- **M3** (in progress, machine-level stack walker): `PathDfsLoop.lean`
  carries the slot layout, `doneCode`, `pushCode`, `pushWrite`. The
  follow-on `reaches_push` proof (lifting `PathDfs.lean::resume_push`
  through the 10-atom sequence via `Code.Reaches.atom_seq`) is the
  next concrete piece; once it closes, `leafCode`, `popCode`,
  `walkLoop`, and `reaches_pathWalk` follow.
- **M4** (pending): `SimReturns.lean` — terminal-bitstring assertion
  that the simulator's output string equals `[exactVerdict (C n) x]`.
- **M5** (pending): `SimDescriber.lean` — composition with the
  existing `CryptoConsistency.CircuitToMachine.Describer` uniformity
  machinery, filling the simulator's input buffer at runtime.
- **M6** (pending): the final `Envelope.ExactSim : TM2.PolySpaceStr`
  assembly via `Code.within_of_long` + `Machine.Outputs.of_code` +
  `PolySpaceExpTimeStr` + `MachineToTuring.Programs.polySpaceStr`.
  Then `machine_bqp_subset_pspace` (in the upstream lattices
  package) closes the inclusion.

## Math ceiling

`Machine.BQP ⊆ Machine.P` is **not** in the scope of this repo.
That inclusion is provably open as of December 2026:

- Bernstein–Vazirani (1993): any classical poly-time simulation of
  `BQP` would imply `P = BPP` under standard derandomization
  conjectures, which is itself open.
- Aaronson–Impagliazzo–Moshkovitz (2014, "algebrization"): any proof
  of `BQP ⊄ P` must be non-relativizing, ruling out the techniques
  that prove `IP = PSPACE` and `BPP ⊂ MA`.
- Aaronson (2002), survey: `BQP ⊆ P` is widely believed false and
  would imply strong new circuit lower bounds.

The achievable end-goal of this Lean development is the strictly
weaker `Machine.BQP ⊆ Machine.PSPACE` (a known-true consequence of
`AmpProb.exactProb_height` + `Envelope.ExactSim`'s template). No
formalization will produce a Lean "proof" of `BQP ⊆ P`.

## Conventions

- `autoImplicit=false`: every argument is explicit. No `autoParam`.
- `warningAsError=true`: every linter warning is a compile error.
  Unused hypotheses must be removed from theorem signatures.
- No `sorry`, no `sorryAx`: every theorem has a complete proof term,
  with `propext`/`Classical.choice`/`Quot.sound` only as the
  baseline axioms. `Crypto.Asm.Cells`-membership or `omega`-unprovable
  cases either reduce cleanly via `simp`/`omega`/`decide` or are
  reformulated into a different statement.
- `Code.Exec.seq + Exec.enlarge (ws_le_*) + agree` plumbing per leaf,
  same shape as `SimDiffLoop.lean` / `SimEntryLookup.lean`.

## Repo metadata

Lab-internal. Remote at
[`aburan28/envelope-simulator`](https://github.com/aburan28/envelope-simulator)
on owner `aburan28`. Default branch `main`. No upstream fork —
this repo is self-contained.

The upstream `crypto-Autoresearcher` / `formal-math / lattices`
sources are *not* mirrored here — only the simulator's own files. If
you need the upstream `Envelope.ExactSim` statement or the
`machine_bqp_subset_pspace` step, those live in
`anthropics/formal-math/lattices`.

## ECDLP / HECDLP direction (new)

Beyond the `Machine.BQP ⊆ Machine.PSPACE` simulator arc, this
repo also carries **problem-statement scaffolds** for parallel
cryptographic-hardness assumptions:

* [`ECDLP_Prime.lean`](ECDLP_Prime.lean) — elliptic curve DLP
  over a prime field `F_p` (genus 1). Short-Weierstrass form,
  discriminant non-singular condition, classical `O(√p)` Pollard-rho
  floor, catalogue of standard curves (secp256k1, Curve25519,
  P-256, BrainpoolP256). Future Lemma work: import Mathlib4's
  `Mathlib.AlgebraicGeometry.EllipticCurve.*` for actual group
  structure.
* [`HECDLP.lean`](HECDLP.lean) — hyperelliptic curve DLP over
  `F_p` for genus 2..5 Jacobians. Companion to
  `hecdlp_covers_genus2-5.md` (cover-splitting theorem, Prym
  dimension-lowering route). The reachable formal chain there
  is genus-general but the audit (`triage_hec.md`) shows
  same-field collectors are all at-or-above rho across the
  current v3 arms.

Both files are doc-only `/-! ... -/` blocks at this stage —
they state scope and connections to upstream Mathlib formalizations
without attempting the proof. Full Lean formalization of the
Weierstrass group operation, Mumford representation, and Cantor's
group law are queued behind the Mathlib4 elliptic-curve library
becoming accessible to the local toolchain.

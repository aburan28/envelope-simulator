/-!
# HECDLP — genus-2–5 hyperelliptic curve DLP over prime fields

This file states the Hyperelliptic Curve Discrete Logarithm Problem
(HECDLP) over a prime field `F_p` for curves of small genus
(`g ∈ {2, 3, 4, 5}`) and connects it to the cover / Prym dimension-
lowering theory already documented in
`hecdlp_covers_genus2-5.md` and `triage_hec.md` in this repo.

It is a **problem-statement scaffold**, not a proof. Full Lean
formalization of the Jacobian arithmetic, the Mumford
representation, and Cantor's group law requires
`Mathlib.AlgebraicGeometry.EllipticCurve.*` and the Jacobian
formalization that is currently upstream-only. This file records
the target and the connection to existing research, not the proof.

## Background references

* `hecdlp_covers_genus2-5.md` — companion to
  `hecdlp_isogeny_asymptotic_audit.md`. States the cover-splitting
  theorem: for a finite cover `f : C → C'` of degree `d` with
  `g(C) = g`, `g(C') = g'`, the Jacobian satisfies
  `J(C) ~ J(C') × Prym(f)` (Poincaré reducibility), and
  `#J(C)(F_q) = #J(C')(F_q) · #Prym(F_q)`. When the prime-order
  subgroup `G ⊂ J(C)(F_q)` lies entirely in either factor, HECDLP
  on `G` reduces to HECDLP in dimension `d* = max(g', g − g')`.
  This is the dimension-lowering cover route.
* `triage_hec.md` — the audit: same-field genus-2/3 collectors are
  at-or-above rho across all current v3 arms (Kummer 8.96–55.94x,
  non-rational isogeny 312x at B=64, genus-3 image 5.36–131.32x
  BSGS / 9.82–364.98x destination). No sub-rho attack leads are
  open except plane-quartic N4 on the GHS-weak family (exponent
  1.045 vs rho 1.475), and that record's rho denominator is under
  correction.

## Problem statement

Given:
* A prime `p`.
* A hyperelliptic curve `C : y² = f(x)` over `F_p` of genus
  `g ∈ {2, 3, 4, 5}`, with `deg f ∈ {2g+1, 2g+2}` and stable
  Jacobian `J(C)(F_p)`.
* Two reduced divisors `D₁, D₂ ∈ J(C)(F_p)` such that
  `n · D₁ = D₂` for some `n ∈ [0, #J(C)(F_p))`.
Find `n`.

## Hardness assumptions recorded

* `HECDLP_hard`: no polynomial-time classical algorithm for
  HECDLP on a random `g ≥ 2` hyperelliptic curve over a
  sufficiently-large prime field `F_p`. The known best classical
  cost is the index-calculus / Semaev–Thériault–Gaudry–Diem
  family, currently subexponential in `g · log p` but exponential
  in the genus squared (`g² · log p`) for `g ≥ 2` once the
  Jacobian has `g² · log p`-bit size.
* `HECDLP_quantum`: Shor's algorithm solves HECDLP on a quantum
  computer in time polynomial in `g · log p` — the
  hyperelliptic-curve analogue of elliptic-curve Shor.

## Connection to envelope-simulator (`Machine.BQP ⊆ Machine.PSPACE`)

HECDLP hardness is the foundational post-quantum security assumption
behind hyperelliptic-curve cryptography (HECC) for the small-genus
regime. The reachable formal link is:

```
  ECDLP (genus 1) hardness       ←→    ECDH / ECDSA security
  HECDLP (genus 2-5) hardness     ←→    HECC security
```

This file does not attempt the formal connection; the broader
chains sit in `hecdlp_covers_genus2-5.md` and the upstream
formal-math/lattices package.

## TODO

* Import `Mathlib.AlgebraicGeometry.EllipticCurve.Affine` once
  Mathlib4 is available locally; this would let the Jacobian
  arithmetic be lifted to actual group-with-arithmetic, not just
  abstract counting.
* State the cover-splitting identity `#J(C)(F_q) = #J(C')(F_q) ·
  #Prym(F_q)` as a Lean `Prop` once Jacobian formalization
  progresses.
* Wire the `JACOBIAN_TRANSFERS.md` routes' `formula_advantage`
  pricing into a structured `Decidable` table.
-/



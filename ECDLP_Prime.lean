/-!
# ECDLP — elliptic curve DLP over a prime field `F_p`

This file states the Elliptic Curve Discrete Logarithm Problem
over a prime field `F_p` (genus 1), complementing the
genus-2..5 HECDLP direction documented in `HECDLP.lean`.

A **problem-statement scaffold**, not a proof. Full Lean
formalization of the group operation on Weierstrass forms via
the secp256k1 / P-256 short-Weierstrass secant-tangent law, and
the formal connection to the ECDSA, ECDH, and EdDSA security
chains, requires Mathlib4's `Mathlib.AlgebraicGeometry
.EllipticCurve.*` upstream — not in the local `formal-math
/lattices` checkout.

## Problem statement

Given:
* A prime `p`.
* A short-Weierstrass curve `E: y² = x³ + a·x + b` over `F_p`
  with non-singular discriminant
  `Δ = -16 · (4·a³ + 27·b²) ≠ 0`.
* Two distinct points `P, Q ∈ E(F_p)` such that `Q = n · P`
  for some `n ∈ [0, #E(F_p))`.

Find `n`.

## Hardness assumptions

* `ECDLP_hard`: no polynomial-time classical algorithm for ECDLP
  on a random Weierstrass curve over a sufficiently-large prime
  field `F_p`. The Pollard-rho bound on `E(F_p)` is `O(√p)` group
  operations; Semaev–Pollard–Gallant–Lambert–Vanstone
  (`sum_polynomial_lambda`) and Gaudry–Diem-style index-calculi
  bring this below `√p` on specific curve families but not in
  general. The current best classical cost on `secp256k1`-style
  curves is the Pollard-rho `√p` regime, i.e. only security
  against `2^128`-class algorithms.
* `ECDLP_quantum`: Shor's algorithm solves ECDLP on a quantum
  computer in time polynomial in `log p`.

## Curve/security-parameter catalogue

| Curve        | Field `F_p` size (bits) | Group order `#E(F_p)` | Classical cost floor      |
|---           |---                     |---                    |---                        |
| secp256k1    | 256                    | ≈ `p` (≈ 2²⁵⁶)        | Pollard-rho: `2¹²⁸` ops   |
| Curve25519   | 255                    | ≈ `p` (with cofactor 8) | Pollard-rho: `2¹²⁵` ops |
| P-256        | 256                    | ≈ `p`                 | Pollard-rho: `2¹²⁸` ops   |
| BrainpoolP256| 256                    | prime (so no neutral) | Pollard-rho: `2¹²⁸` ops   |

All standard curves rely on ECDLP-hardness for their security
statement. ECDSA, ECDH, EdDSA, Schnorr, X25519, X448 all reduce
to ECDLP (or its Diffie-Hellman / decisional variant) for
provable-security statements under standard assumptions.

## Connection to HECDLP

ECDLP is the `g = 1` special case of HECDLP. The 'genus-1
hyperelliptic' curve `y² = x³ + a·x + b` is exactly a short-
Weierstrass elliptic curve, and its Jacobian is the curve
itself. The genus-2..5 HECDLP formalization in `HECDLP.lean`
generalizes this; the cover routes from `hecdlp_covers_genus2-5.md`
(specifically the dimension-lowering Prym route) become
substantially more interesting at `g ≥ 2`.

## Connection to the envelope-simulator arc

The simulator formalization (committed in this repo via the
`PathDfsLoop.lean` and the upstream `formal-math/lattices`
package) is a constructive proof that `BQP ⊆ PSPACE`. The
quantum hardness of ECDLP ↔ the absence of a polynomial-time
classical algorithm for ECDLP is part of why ECDSA / ECDH /
EdDSA / Schnorr are believed secure against classical attacks
but broken by `log p`-time quantum attacks. The formal chain
between ECDLP hardness and `P ≠ PSPACE` (much less `P ≠ BQP`)
is non-trivial — and is not in scope of this file.

## TODO

* Import `Mathlib.AlgebraicGeometry.EllipticCurve.Affine` /
  `Group` / `Projective` once Mathlib4 is available locally.
* State ECDLP_DDH (Decisional Diffie-Hellman) and ECDLP_CDH
  (Computational Diffie-Hellman) explicitly, and the
  ECDLP-hardness ↔ CDH-equivalence conjectures.
* Reduce the short-Weierstrass group operation to the
  secp256k1 / Curve25519 / P-256 case-specific reductions.
-/


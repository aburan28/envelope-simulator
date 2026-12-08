/-!
# ECDLP_DDH — Decisional Diffie-Hellman problem on elliptic curves

Final leg of the standard Diffie-Hellman trio: for an elliptic
curve `E(F_p)`, the **Decisional Diffie-Hellman problem** (DDHP)
asks to distinguish a real DH-triple `(G, a·G, b·G, a·b·G)` from
a uniformly-random `(G, a·G, b·G, C)` where `C` is drawn from
`E(F_p)` independently of `G, a, b`.

A **problem-statement scaffold**, not a proof. Full formalization
requires Mathlib4's `Mathlib.AlgebraicGeometry.EllipticCurve.*`
and the gap-DH separation results upstream.

## Problem statement (DDH on E(F_p))

Given:
* A short-Weierstrass curve `E: y² = x³ + a·x + b` over `F_p`.
* Generator `G ∈ E(F_p)` of large prime order `q`.
* Points `A, B, C ∈ E(F_p)`.

Decide whether `C = a · b · G` for some `a, b` with `A = a·G`,
`B = b·G`, OR whether `C` is uniformly distributed on `E(F_p)`
(independent of `A, B`).

## Theoretical hierarchy (DDH vs CDH vs ECDLP)

```
DDH "easier"            ←  CDH         ←  ECDLP
distinguishing          inversion     finding the
                       computation    scalar a
```

The standard equivalence chain on standard Weierstrass curves:

* `DDH ⪯ CDH ⪯ ECDLP`. Both reductions are **trivial**:
  producing `a · b · G` from any `a, b` shows that an ECDSAP
  solver (or CDHP solver) trivially answers DDH by checking
  `C = a·b·G`.
* The converse `DDH ⪰ ECDLP` is provably **false in general**
  on a randomly-chosen Weierstrass curve — but is conjectured
  under the **Decisional Diffie-Hellman assumption**. Shoup
  (1997) showed that if DDH is hard, the group must have
  special structure (e.g., be a subgroup of a quadratic
  algebraic curve / pairing-friendly curves like BN254).

## Concrete standard-curve status

| Curve        | Group structure       | DDH assumption |
|---           |---                    |---             |
| secp256k1    | prime-order           | **Hard**       |
| Curve25519   | cofactor 8 (Montgomery) | **Hard**     |
| P-256        | prime-order           | **Hard**       |
| BN254        | pairing-friendly      | **Easy** (pairing breaks it) |
| BLS12-381    | pairing-friendly      | **Easy**       |

Pairing-friendly curves (BN254, BLS12-381) are well-suited for
**identity-based encryption** (Boneh–Franklin) and zk-SNARK
protocols (Groth16, Plonk), but explicitly unsuitable for
DDH-based protocols because the pairing gives a polynomial-time
DDH distinguisher. ECDSA, ECDH, X25519 stay on non-pairing
curves precisely because DDH must remain hard.

## Lean signatures (skeleton)

```
def ddh_solve : Distinguish_DDH := ...
  -- Distinguishing predicate.

theorem ddh_reduces_to_cdh :
    (∀ ε > 0, DDH_solver_advantage ≥ ε) 
    ⟹ (∃ cdt_solver, ∀ test_inputs, 
        CDH_solve cdt_solver test_inputs = ...)
```

The implication in `ddh_reduces_to_cdh` is **one direction only**;
the `DDH ⪰ ECDLP` direction is false in general per Shoup (1997).

## TODO

* Import `Mathlib.AlgebraicGeometry.EllipticCurve.*` once
  available.
* State Shoup's lower bound (`DDH ⪰ ECDLP` fails, requires
  special structure) formally.
* Reduce ECDSA security (EUF-CMA game) to CDHP and DDH
  reduction patterns.
-/


/-!
# ECDLP_CDH — Computational Diffie-Hellman problem on elliptic curves

This file formally records the Computational Diffie-Hellman problem
(CDHP) on an elliptic curve `E(F_p)`, the third leg of the
new ECDLP / HECDLP direction. CDHP is the DLP-adjacent computational
problem underlying ECDH (Elliptic Curve Diffie-Hellman key
agreement) — itself the foundation of ECDSA, X25519, and most
TLS-curve-based protocols.

A **problem-statement scaffold**, not a proof. Full Lean
formalization requires Mathlib4's
`Mathlib.AlgebraicGeometry.EllipticCurve.Affine` / `Group` /
`Projective` upstream plus a formal reduction between ECDLP
and CDH under standard cryptographic assumptions.

## Problem statement (CDH on E(F_p))

Given:
* A prime `p` and short-Weierstrass curve `E: y² = x³ + a·x + b`
  over `F_p` with non-singular discriminant `Δ ≠ 0`.
* Generator point `G ∈ E(F_p)` (a public parameter, of large
  prime order `q`).
* Two points `A = a · G` and `B = b · G` where `a, b ∈ [0, q)` are
  secret scalars.

Find `C = a · b · G ∈ E(F_p)`.

## Hardness relations

* `CDH ⪯ ECDLP`: knowledge of `log_G A` (called the "Diffie-Hellman
  inversion" or "discrete log in this triple") trivially lifts to
  the standard ECDLP on `(G, A)` or `(G, B)`. So CDH is no harder
  than ECDLP.
* `CDH ≷ ECDLP`: the converse is the **Gap Diffie-Hellman**
  conjecture — that CDHP is uniformly hard `⇔` ECDLP for typical
  curves. Proved for certain families (Boneh–Lynn–Shacham-style
  bilinear-map groups) and conjectured for standard Weierstrass
  curves. Open in general.
* `CDH ⪰ ECDLP-`: the existence of a tight reduction in the
  opposite direction is open: a polynomial-time CDH solver does
  not provably imply a polynomial-time ECDLP solver on the same
  group. This asymmetry is what makes CDH *just slightly weaker*
  than ECDLP but typically treated as equivalent in cryptographic
  practice.

## Practical use

ECDH key agreement (X25519, an instance of Montgomery-form
ECDH) is used in:

* TLS 1.3 (curve25519 / secp256r1 cipher suites).
* SSH host-key authentication (secp256r1 / Ed25519).
* WireGuard / IPsec.
* Signal's X3DH / PQXDH post-quantum augmentation.
* Bitcoin / Lightning Network (secp256k1 ECDH sub-protocol).

All rely on CDHP-hardness for security; ECDSA additionally
relies on a slight variant (the *existential unforgeability under
chosen-message attacks*, EUF-CMA) which reduces to ECDLP via
Fischlin–Schnorr–Pointcheval–Stern.

## Lean signatures (skeleton)

```
structure WeierstrassForm (p : Nat) where
  a b : ZMod p

structure ECDH_Inputs {p : Nat} (E : WeierstrassForm p) where
  G : WECPoint E
  A B : WECPoint E
  q_G : Nat

def ecdh_solve : ECDH_Inputs E → WECPoint E → Prop
  | inputs, C => ∃ a b : Nat,
       a < inputs.q_G ∧ b < inputs.q_G
       ∧ inputs.A = Scalar.mul a inputs.G
       ∧ inputs.B = Scalar.mul b inputs.G
       ∧ C = Scalar.mul (a * b) inputs.G

theorem ecdh_to_ecdlp_reduction
    (solve : (inputs : ECDH_Inputs E) → ecdh_solve inputs)
    (p_gen q_G : Cryptographic_Adversary_Trace) :
    ecdl p_gen q_G  -- (a full ECDLP solver)
```

The conversion `CDHP ≷ ECDLP` via a tight reduction in either
direction is open in general; the upstream gap is documented
in `https://eprint.iacr.org/1999/018` (Maurer–Wolf) and remains
the key open problem around which much of the curve-secure DL
security research is structured.

## TODO

* Once Mathlib4 ECC library is available: load `WeierstrassForm`
  via `Mathlib.AlgebraicGeometry.EllipticCurve.Affine`, define
  the `Group` instance for `WECPoint` via the formal point-addition
  law, and prove the `ecdh_to_ecdlp_reduction` step.
* State the Maurer–Wolf separation and the
  Boneh–Lynn–Shacham bilinear-pairing-CDH equivalence
  explicitly.
* Reduce ECDSA security (EUF-CMA) to ECDLP and CDH variants.
-/


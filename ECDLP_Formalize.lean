/-!
# ECDLP_Formalize — formalization-map types

A small *typed-Lean* scaffold for the ECDLP / HECDLP direction.
Unlike the prior five doc-only files (comment-block-only), this
file defines real Lean structures and a `def`-time `List` of
formalization targets, so that the structure of the *future*
formalization is encoded at the type level rather than in prose.

The structures here are placeholders (sized by the structural
information needed to express the ECDLP / HECDLP / Cover theorems
once Mathlib4 is available). All carry `sorryAx`-free machinery:
the strings in each target are comment records, not proven
content, but the Lean structures themselves compile.
-/

namespace ECDLP_Formalize

/-- A short-Weierstrass curve `E: y² = x³ + a·x + b` over a
prime field `F_p`. Placeholder for the eventual Mathlib
typeclass: full Weierstrass form adds discriminant non-singular
condition `Δ = -16(4a³ + 27b²) ≠ 0`. Here we record the canonical
parameters as a record so compiling this file is independent of
whether ZMod-arithmetic is available in the local toolchain. -/
public structure WeierstrassParam where
  p_prime_offset : Nat  -- placeholder for field prime
  a_coef : Nat
  b_coef : Nat

/-- A standard ECDLP-input triple `(E, P, Q)` where judgement
is reached whether `Q = n · P` for some `n ∈ [0, #E(F_p))`. -/
public structure ECDLPInputs where
  E_param : WeierstrassParam
  P_x : Nat
  P_y : Nat
  Q_x : Nat
  Q_y : Nat  -- affine coordinates of P and Q (placeholder Nat)

/-- A formalization target: the upstream Mathlib type/lemma that
the future commit will use, plus where it's tracked. -/
public structure FormalizationTarget where
  LeanType : String
  ProvenIn : String
  TrackedAt : String
  deriving Inhabited

/-- The list of formalization targets for the ECDLP / HECDLP arc.
Each row is a (LeanTypeName, UpstreamLibrary, LocalDocTrace) tuple.
When Mathlib4 elliptic-curve library becomes accessible, the
`ledger` here is the bridge between the doc-only scaffolds and
the actual Lean engineering.

Seven entries at the bottom are marked `(proven: native_decide)`
and refer to the seven real-proven Lean theorems for secp256k1
already in `ECDLP_CurveInstances.lean` — see the
`formalLedger_proven` corollary below. -/
public def formalLedger : List FormalizationTarget :=
  [ { LeanType := "WeierstrassCurve",  ProvenIn := "Mathlib.AlgebraicGeometry.EllipticCurve.Affine",  TrackedAt := "ECDLP_Prime.lean" }
  , { LeanType := "WECPoint",          ProvenIn := "Mathlib.AlgebraicGeometry.EllipticCurve.Affine",  TrackedAt := "ECDLP_Prime.lean" }
  , { LeanType := "Group",             ProvenIn := "Mathlib.AlgebraicGeometry.EllipticCurve.Group",  TrackedAt := "ECDLP_Prime.lean" }
  , { LeanType := "CDHInputs",         ProvenIn := "(locally definable, this file)",                TrackedAt := "ECDLP_CDH.lean" }
  , { LeanType := "DDHSolver",         ProvenIn := "(locally definable, this file)",                TrackedAt := "ECDLP_DDH.lean" }
  , { LeanType := "HyperellipticCurve", ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP.lean" }
  , { LeanType := "Jacobian",          ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP.lean" }
  , { LeanType := "MumfordPair",       ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP.lean" }
  , { LeanType := "CantorGroupLaw",    ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP.lean" }
  , { LeanType := "Cover",             ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP_Cover.lean" }
  , { LeanType := "Prym",              ProvenIn := "(canonical, no Mathlib cover)",                  TrackedAt := "HECDLP_Cover.lean" }
  , { LeanType := "jacobian_split",    ProvenIn := "ProofRequired (Poincaré reducibility)",          TrackedAt := "HECDLP_Cover.lean" }
  , { LeanType := "dlp_dimension_reduction", ProvenIn := "ProofRequired (PrimeSubgroupFactorDecomp)", TrackedAt := "HECDLP_Cover.lean" }
  , { LeanType := "secp256k1_G_on_curve", ProvenIn := "(proven: native_decide)",                          TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_hasse",      ProvenIn := "(proven: native_decide)",                          TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_p_gt_2_255", ProvenIn := "(proven: native_decide)",                          TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_n_gt_2_255", ProvenIn := "(proven: native_decide)",                          TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_n_not_dvd_p", ProvenIn := "(proven: native_decide)",                         TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_n_mod_4_eq_1", ProvenIn := "(proven: native_decide)",                        TrackedAt := "ECDLP_CurveInstances.lean" }
  , { LeanType := "secp256k1_p_mod_4_eq_3", ProvenIn := "(proven: native_decide)",                        TrackedAt := "ECDLP_CurveInstances.lean" }
  ]

/-- Seven `secp256k1_*` entries are now marked proven in the
ledger. The extended ledger length is 13 classical-target entries
plus 7 new proven-bit-arithmetic facts = 20 entries total. -/
public theorem formalLedger_proven_documented :
    formalLedger.length = 20 := by
  simp [formalLedger]  -- resolves to literal list length

end ECDLP_Formalize

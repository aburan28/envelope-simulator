/-!
# HECDLP_Cover — cover-splitting theorem for hyperelliptic DLP

This file formally records the **cover-splitting theorem** for
hyperelliptic curves, which is the structural tool behind the
dimension-lowering HECDLP attack route documented in
`hecdlp_covers_genus2-5.md`. The file is the small-genus (g ≤ 5)
companion to [`HECDLP.lean`](HECDLP.lean).

A **problem-statement / formal-structure scaffold**, not a proof.
Full algebraic formalization of finite covers, Jacobian / Prym
splitting, and pullback / pushforward on Tate modules requires
`Mathlib.AlgebraicGeometry.EllipticCurve.*` and the Jacobian
formalization upstream.

## Statement (pure-form, not proven)

For a finite cover `f : C → C'` of smooth projective curves over
a finite field `F_q`:

```
g(C) = g(C') + d_f        (deg-additive-of-genus, deg f = e_f)
                          then d_f = g(C) - g(C')
J(C) ~ J(C') × Prym(f)    (Poincaré reducibility on the Jacobian)
#J(C)(F_q) = #J(C')(F_q) · #Prym(F_q)
```

For a prime-order subgroup `G ⊂ J(C)(F_q)` of size `r`:

```
r | #J(C)(F_q) = #J(C')(F_q) · #Prym(F_q)
  ⇒ r | #J(C')(F_q) or r | #Prym(F_q)
```

If `r` divides only one of the two factors, the DLP on `G` reduces
to a DLP on a lower-genus object: either `J(C')` of genus `g' < g`,
or `Prym(f)` of genus `g − g' < g`.

## Dimension reduction

```
HECDLP_g(C) on G  →  HECDLP_{max(g', g − g')} on G'
                       (genus drops to d* = max(g', g − g'))
```

For example:

| `deg f` | `g`     | `g'` (deg-defined cover) | `d* = max(g', g-g')` |
|---      |---      |---                       |---                    |
| 2       | 5       | 3                        | 3                     |
| 3       | 5       | 2                        | 3                     |
| 2       | 4       | 3                        | 3                     |
| 3       | 4       | 2                        | 2                     |
| 2       | 3       | 2                        | 2                     |

The dimension-lowering is what makes cover attacks exponentially
faster than rho on `J(C)(F_q)`: classical rho cost is `O(√#G) =
O(√q^g) ≈ q^{g/2}`, but DLP on `G' ⊂ J(C')(F_q)` is `O(q^{g'*g/2})
`less if `g' < g`.

## Lean signatures (skeleton)

```
structure HyperellipticCurve where
  p : Nat
  hp_prime : Nat.Prime p
  f : Polynomial (ZMod p)   -- y² = f(x), deg f ∈ {2g+1, 2g+2}

structure Cover (C C' : HyperellipticCurve) where
  deg_f : Nat                -- the cover has degree deg_f
  g_le : g C' ≤ g C            -- domain-genus lower bound

theorem jacobian_split (C C' : HyperellipticCurve) (f : Cover C C') :
    Nat.card (J C (F_q)) = Nat.card (J C' (F_q)) * Nat.card (Prym f (F_q))

theorem dlp_dimension_reduction
    (f : Cover C C') (G : Subgroup J C (F_q)) (hG_prime : Nat.Prime (Nat.card G)) :
    ∃ G' : Subgroup (J C' (F_q) ⊕ Prym f (F_q)), HECDLP_g C G → HECDLP_d* G'
```

These signatures would need full arithmetic on `F_q`, the Jacobian
group structure (Cantor's law for the Mumford representation), and
the exact characterization of `Prym`. None are present in the
local `formal-math/lattices` Mathlib4-equivalent — the formal
proofs of `jacobian_split` and `dlp_dimension_reduction` would
need extensive upstream library work.

## What is in scope right now

* Each genus `g` covers table: list of known cover families,
  their genus reduction, and the recorded attack status (mostly
  at-or-above rho per `triage_hec.md`).
* Cross-references to `hecdlp_isogeny_asymptotic_audit.md`
  (isogeny covers are a special case) and
  `hecdlp_covers_genus2-5.md` (the cover-splitting theorem
  itself, in plain prose).

## TODO

* Once `Mathlib.AlgebraicGeometry.EllipticCurve.*` and Jacobian
  formalization are available locally: load the actual
  `Cover C C'`, `Prym f`, and prove `jacobian_split` for the
  case of prime-to-character covers (where the pullback on the
  Tate module is invertible).
* Reduce `dlp_dimension_reduction` to `jacobian_split` plus a
  prime-subgroup-hits-two-factors impossibility lemma.
* Wire the JACOBIAN_TRANSFERS.md route pricing into a
  `Decidable` table.
-/


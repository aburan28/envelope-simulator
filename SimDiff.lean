module

public import SimFlags

/-!
# One round of the comparison loop

The entry a gate applies is selected by comparing two basis words bit by bit: the gate's entry is
live exactly when the words agree off the gate's wires. `SimAgree.lean` counts the offending bits,

`diff w k q bX bY = ∑_{i < w} [bX i ≠ bY i] · (1 - [i is one of the wires])`,

and this file runs one round of that count on the machine: read the two bits, compare them, ask
whether the position is one of the gate's wires (the flag folded in `SimFlags.lean`), multiply,
add into the accumulator, and advance. Everything is branch-free; the only branch is the loop
condition `i = w`, and the round is proved as a `Reaches` with the untouched registers named.

The registers: `XA`, `YA` are the base addresses of the two basis words, `w` the width, `d` the
accumulator, `i` the position. `a`, `b`, `n`, `sk`, `t`, `e`, `u1`, `u2` are scratch (with
`sm = a` of the wire flag reused as scratch, and `sk` reused for the product), `dl` the data
register of the loads.
-/

namespace Envelope.Diff

open Crypto Crypto.Asm Crypto.Asm.Arith Crypto.Prog
open Envelope.Arith Envelope.Bool Envelope.Agree Envelope.Pick
open Envelope.Flags
open scoped Crypto.Asm
open scoped PolyBd

/-- `x` is none of the registers in `L`. -/
@[expose] public def apartFrom (x : ℕ) (L : List ℕ) : Prop := ∀ r ∈ L, x ≠ r

public theorem not_mem_of_apartFrom {x : ℕ} {L : List ℕ} (h : apartFrom x L) : x ∉ L :=
  fun hx => h x hx rfl

/-! ## The round -/

/-- One round: `a := mem[XA + i]`, `b := mem[YA + i]`, `n := [a ≠ b]`,
`sk := [i is one of the wires]`, `sk := n · (1 ∸ sk)`, `d := d + sk`, `i := i + 1`. -/
@[expose] public def diffRound (k : ℕ) (q : ℕ → ℕ) (XA YA d i a b n sk t e u1 u2 dl : ℕ)
    (td ta : ℕ) : Code Empty Empty :=
  .seq (bitCode XA i a t dl td ta)
    (.seq (bitCode YA i b t dl td ta)
      (.seq (neqCode a b n e u1 u2 td ta)
        (.seq (skipCode k q i sk t a e u1 u2 td ta)
          (.seq (Envelope.Bool.notFlag t sk td ta)
            (.seq (Envelope.Arith.mul sk (.reg n) (.reg t) td ta)
              (.seq (Macro.addA d (.reg sk) td ta).body
                (Macro.addA i (.lit 1) td ta).body))))))

/-- The address registers one round writes. -/
@[expose] public def roundRegs (a b n sk t e u1 u2 d i : ℕ) : List ℕ :=
  [a, b, n, sk, t, e, u1, u2, d, i]

/-- Its steps. -/
@[expose] public def diffRoundCost (k : ℕ) (XAV YAV Xb Yb : ℕ)
    (d i a b n sk t e u1 u2 : ℕ) (R : ℕ) (td ta T N : ℕ) : ℕ :=
  bitCost XAV i t td ta T N +
    (bitCost YAV i t td ta T N +
      (neqCost a b n e u1 u2 Xb Yb td ta T N +
        (skipCost k sk t a R td ta T N +
          (1 + (Macro.subA t (.reg sk) td ta).cost T N +
            (Envelope.Arith.mulCost (min T N) +
              ((Macro.addA d (.reg sk) td ta).cost T N +
                (Macro.addA i (.lit 1) td ta).cost T N))))))

/-- A write set of the address registers with the temporaries is inside `wsD`. -/
public theorem wsA_le_wsD (dl : ℕ) (L : List ℕ) (td ta : ℕ) : wsA L td ta ≤ wsD dl L td ta := by
  refine ⟨?_, le_rfl⟩
  intro c hc
  exact Envelope.Flags.cells_mono (fun _ h => Set.mem_insert_of_mem dl h) (fun _ h => h) (fun _ h => h) hc

/-- A sum of `[i = q j]` over `k` wires is at most `k`. -/
public theorem sumAt_le (C : Store) (s k : ℕ) (q : ℕ → ℕ) (i : ℕ) :
    Envelope.Flags.sumAt C s k q i ≤ k := by
  simp only [Envelope.Flags.sumAt]
  rw [wires_sum]
  calc ∑ j : Fin k, eqb (C.aregs i) (C.aregs (q (s + ↑j))) ≤ ∑ _j : Fin k, 1 :=
        Finset.sum_le_sum (fun j _ => eqb_le_one _ _)
    _ = k := by simp

/-- `(a - b) + (b - a) ≤ max a b`. -/
public theorem sub_add_sub_le (a b : ℕ) : (a - b) + (b - a) ≤ max a b := by
  omega

set_option maxHeartbeats 16000000 in
/-- One round of the comparison count. -/
public theorem reaches_diffRound {k : ℕ} {q : ℕ → ℕ}
    {XA YA d i a b n sk t e u1 u2 dl td ta T N R I Dv XAV YAV : ℕ} {C : Store}
    (hdis : [a, b, n, sk, t, e, u1, u2].Nodup)
    (hifree : apartFrom i [a, b, n, sk, t, e, u1, u2])
    (hdfree : apartFrom d [a, b, n, sk, t, e, u1, u2])
    (hXAfree : apartFrom XA [a, b, n, sk, t, e, u1, u2, d, i])
    (hYAfree : apartFrom YA [a, b, n, sk, t, e, u1, u2, d, i])
    (hdi : i ≠ d)
    (ha : a < ta) (hb : b < ta) (hn : n < ta) (hsk : sk < ta) (ht : t < ta)
    (he : e < ta) (hu1 : u1 < ta) (hu2 : u2 < ta) (hi : i < ta) (hd : d < ta)
    (hXA : XA < ta) (hYA : YA < ta)
    (hq : ∀ j ∈ wires 0 k, q j < ta)
    (hqfree : ∀ j ∈ wires 0 k, apartFrom (q j) [i, a, b, n, sk, t, e, u1, u2, d])
    (eXA : C.aregs XA = XAV) (eYA : C.aregs YA = YAV)
    (eI : C.aregs i = I) (eD : C.aregs d = Dv)
    (hIc : Cheap T I) (hIN : I ≤ N) (hkN : k ≤ N)
    (hqc : ∀ j ∈ wires 0 k, Cheap T (C.aregs (q j)))
    (hqn : ∀ j ∈ wires 0 k, C.aregs (q j) ≤ N)
    (hXb1 : (C.mem (XAV + I)).toNat ≤ 1) (hYb1 : (C.mem (YAV + I)).toNat ≤ 1)
    (h1T : 1 ≤ T) (h1N : 1 ≤ N) (hNT : N ≤ T)
    (hRwire : ∀ j ∈ wires 0 k, wireCost i (q j) e u1 u2 a I (C.aregs (q j)) td ta T N ≤ R) :
    (diffRound k q XA YA d i a b n sk t e u1 u2 dl td ta).Reaches
      (wsD dl ([a, b, n, sk, t, e, u1, u2, d, i]) td ta) C fun D m =>
      D.aregs i = I + 1 ∧
        D.aregs d = Dv + neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat) *
          (1 - skipb k (fun j => C.aregs (q j)) I) ∧
        D.aregs XA = XAV ∧ D.aregs YA = YAV ∧
        (∀ j ∈ wires 0 k, D.aregs (q j) = C.aregs (q j)) ∧
        D.mem = C.mem ∧
        m ≤ diffRoundCost k XAV YAV ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat)
          d i a b n sk t e u1 u2 R td ta T N := by
  -- the pairwise distinctness of the scratch registers
  have hab : a ≠ b := by intro h; subst h; simp at hdis
  have hat : a ≠ t := by intro h; subst h; simp at hdis
  have hae : a ≠ e := by intro h; subst h; simp at hdis
  have hau1 : a ≠ u1 := by intro h; subst h; simp at hdis
  have hau2 : a ≠ u2 := by intro h; subst h; simp at hdis
  have han : a ≠ n := by intro h; subst h; simp at hdis
  have hbe : b ≠ e := by intro h; subst h; simp at hdis
  have hbu1 : b ≠ u1 := by intro h; subst h; simp at hdis
  have hbu2 : b ≠ u2 := by intro h; subst h; simp at hdis
  have hbn : b ≠ n := by intro h; subst h; simp at hdis
  have heu1 : e ≠ u1 := by intro h; subst h; simp at hdis
  have heu2 : e ≠ u2 := by intro h; subst h; simp at hdis
  have hu12 : u1 ≠ u2 := by intro h; subst h; simp at hdis
  have hen : e ≠ n := by intro h; subst h; simp at hdis
  have hnt : n ≠ t := by intro h; subst h; simp at hdis
  have hnu1 : n ≠ u1 := by intro h; subst h; simp at hdis
  have hnu2 : n ≠ u2 := by intro h; subst h; simp at hdis
  have hskn : n ≠ sk := by intro h; subst h; simp at hdis
  have hna : n ≠ a := by intro h; subst h; simp at hdis
  have hne : n ≠ e := by intro h; subst h; simp at hdis
  have hskt : sk ≠ t := by intro h; subst h; simp at hdis
  -- stage 1: `a := mem[XA + i]`
  obtain ⟨D1, m1, hE1, ha1, hXA1, hi1, hm1⟩ :=
    reaches_bitCode (A := XA) (i := i) (a := a) (t := t) (d := dl) (td := td) (ta := ta)
      (T := T) (N := N) (AV := XAV) (IV := I)
      hXA hi ht (hXAfree t (by simp)) (hifree t (by simp))
      (hXAfree a (by simp)) (hifree a (by simp)) eXA eI hIc hIN
  have hmem1 : ∀ v, D1.mem v = C.mem v := fun v =>
    hE1.agree.mem v (notMemD (d := dl) (L := [a, t]) (td := td) (ta := ta))
  -- stage 2: `b := mem[YA + i]`
  have hYA1 : D1.aregs YA = YAV :=
    (keepD hE1.agree YA (by simp [hYAfree a (by simp), hYAfree t (by simp)]) hYA).trans eYA
  obtain ⟨D2, m2, hE2, hb2, hYA2, hi2, hm2⟩ :=
    reaches_bitCode (A := YA) (i := i) (a := b) (t := t) (d := dl) (td := td) (ta := ta)
      (T := T) (N := N) (AV := YAV) (IV := I)
      hYA hi ht (hYAfree t (by simp)) (hifree t (by simp))
      (hYAfree b (by simp)) (hifree b (by simp)) hYA1 hi1 hIc hIN
  have hbC : D2.aregs b = (C.mem (YAV + I)).toNat := by rw [hb2, hmem1]
  have ha2 : D2.aregs a = (C.mem (XAV + I)).toNat :=
    (keepD hE2.agree a (by simp [hab, hat]) ha).trans ha1
  -- stage 3: `n := [a ≠ b]`
  have hXbN : (C.mem (XAV + I)).toNat ≤ N := le_trans hXb1 h1N
  have hYbN : (C.mem (YAV + I)).toNat ≤ N := le_trans hYb1 h1N
  have hXbc : Cheap T ((C.mem (XAV + I)).toNat) := Or.inl (le_trans hXb1 h1T)
  have hYbc : Cheap T ((C.mem (YAV + I)).toNat) := Or.inl (le_trans hYb1 h1T)
  have hYXc : Cheap T ((C.mem (YAV + I)).toNat - (C.mem (XAV + I)).toNat) :=
    Or.inl (le_trans (le_trans (Nat.sub_le _ _) hYb1) h1T)
  have hYXN : (C.mem (YAV + I)).toNat - (C.mem (XAV + I)).toNat ≤ N :=
    le_trans (le_trans (Nat.sub_le _ _) hYb1) h1N
  have hsum1 : ((C.mem (XAV + I)).toNat - (C.mem (YAV + I)).toNat) +
      ((C.mem (YAV + I)).toNat - (C.mem (XAV + I)).toNat) ≤ 1 := by omega
  have hSc : Cheap T (((C.mem (XAV + I)).toNat - (C.mem (YAV + I)).toNat) +
      ((C.mem (YAV + I)).toNat - (C.mem (XAV + I)).toNat)) := Or.inl (le_trans hsum1 h1T)
  have hSN : ((C.mem (XAV + I)).toNat - (C.mem (YAV + I)).toNat) +
      ((C.mem (YAV + I)).toNat - (C.mem (XAV + I)).toNat) ≤ N := le_trans hsum1 h1N
  obtain ⟨D3, m3, hE3, hn3, ha3, hb3, hm3⟩ :=
    reaches_neqCode (x := a) (y := b) (n := n) (e := e) (u1 := u1) (u2 := u2)
      (X := (C.mem (XAV + I)).toNat) (Y := (C.mem (YAV + I)).toNat)
      (td := td) (ta := ta) (T := T) (N := N)
      ha hb hn he hu1 hu2
      hae hau1 hau2 hbe hbu1 hbu2 heu1 heu2 hu12
      han hbn hen ha2 hbC hXbc hYbc hXbN hYbN hYXc hYXN hSc hSN h1T h1N
  -- the wire values and the index at stage 4
  have hi3 : D3.aregs i = I :=
    (keepA hE3.agree i (by simp [hifree n (by simp), hifree e (by simp),
      hifree u1 (by simp), hifree u2 (by simp)]) hi).trans hi2
  have hq3 : ∀ j ∈ wires 0 k, D3.aregs (q j) = C.aregs (q j) := by
    intro j hj
    have hqf := hqfree j hj
    have h1 : D1.aregs (q j) = C.aregs (q j) :=
      keepD hE1.agree (q j) (by simp [hqf a (by simp), hqf t (by simp)]) (hq j hj)
    have h2 : D2.aregs (q j) = D1.aregs (q j) :=
      keepD hE2.agree (q j) (by simp [hqf b (by simp), hqf t (by simp)]) (hq j hj)
    have h3 : D3.aregs (q j) = D2.aregs (q j) :=
      keepA hE3.agree (q j) (by simp [hqf n (by simp), hqf e (by simp),
        hqf u1 (by simp), hqf u2 (by simp)]) (hq j hj)
    exact (h3.trans h2).trans h1
  -- the bounds the wire flag needs, at stage 4
  have hbcD : ∀ j ∈ wires 0 k, Cheap T (I - D3.aregs (q j)) ∧
      Cheap T (D3.aregs (q j) - I) ∧
      Cheap T ((I - D3.aregs (q j)) + (D3.aregs (q j) - I)) := by
    intro j hj
    rw [hq3 j hj]
    refine ⟨Or.inl (le_trans (le_trans (Nat.sub_le _ _) hIN) hNT),
      Or.inl (le_trans (le_trans (Nat.sub_le _ _) (hqn j hj)) hNT), Or.inl ?_⟩
    exact le_trans (le_trans (sub_add_sub_le _ _) (max_le hIN (hqn j hj))) hNT
  have hbnD : ∀ j ∈ wires 0 k, I - D3.aregs (q j) ≤ N ∧
      D3.aregs (q j) - I ≤ N ∧
      (I - D3.aregs (q j)) + (D3.aregs (q j) - I) ≤ N := by
    intro j hj
    rw [hq3 j hj]
    exact ⟨le_trans (Nat.sub_le _ _) hIN, le_trans (Nat.sub_le _ _) (hqn j hj),
      le_trans (sub_add_sub_le _ _) (max_le hIN (hqn j hj))⟩
  have hS3 : Envelope.Flags.sumAt D3 0 k q i ≤ N := by
    have hEq : Envelope.Flags.sumAt D3 0 k q i = Envelope.Flags.sumAt C 0 k q i := by
      simp only [Envelope.Flags.sumAt]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [hi3, hq3 j hj, eI]
    rw [hEq]
    exact le_trans (sumAt_le C 0 k q i) hkN
  have hR3 : ∀ j ∈ wires 0 k, wireCost i (q j) e u1 u2 a I (D3.aregs (q j)) td ta T N ≤ R := by
    intro j hj
    rw [hq3 j hj]
    exact hRwire j hj
  -- stage 4: `sk := [i is one of the wires]`
  obtain ⟨D4, m4, hE4, hsk4, hi4, hq4, hm4⟩ :=
    reaches_skipCode (k := k) (q := q) (i := i) (sk := sk) (t := t) (sm := a)
      (e := e) (u1 := u1) (u2 := u2) (td := td) (ta := ta) (T := T) (N := N) (R := R) (I := I)
      hi hsk ht ha he hu1 hu2
      (hifree e (by simp)) (hifree u1 (by simp)) (hifree u2 (by simp))
      (hifree a (by simp)) (hifree t (by simp)) (hifree sk (by simp))
      hae hau1 hau2 hat
      heu1 heu2 hu12 hskt
      hq
      (fun j hj => by
        refine ⟨(hqfree j hj) i (by simp), (hqfree j hj) e (by simp),
          (hqfree j hj) u1 (by simp), (hqfree j hj) u2 (by simp),
          (hqfree j hj) a (by simp), (hqfree j hj) t (by simp),
          (hqfree j hj) sk (by simp)⟩)
      hi3 hIc hIN
      (fun j hj => by rw [hq3 j hj]; exact hqc j hj)
      (fun j hj => by rw [hq3 j hj]; exact hqn j hj)
      hbcD hbnD h1T h1N hNT hS3 hR3
  have hskipC : skipb k (fun j => D3.aregs (q j)) I = skipb k (fun j => C.aregs (q j)) I := by
    simp only [skipb]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hq3 j (by rw [mem_wires]; omega)]
  have hskC : D4.aregs sk = skipb k (fun j => C.aregs (q j)) I := by
    rw [hsk4, skipSumOf_eq, skipSum_eq]
    exact hskipC
  -- stage 5: `t := 1 ∸ sk`
  obtain ⟨D5, m5, hE5, ht5, hm5⟩ :=
    reaches_notFlag (f := t) (x := sk) (X := skipb k (fun j => C.aregs (q j)) I)
      (td := td) (ta := ta) (T := T) (N := N)
      ht hsk hskt hskC (Or.inl (le_trans (skipb_le_one _ _ _) h1T))
      (le_trans (skipb_le_one _ _ _) h1N)
  -- stage 6: `sk := n · t`
  have hn5 : D5.aregs n = neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat) :=
    ((keepAddr hnt hn hE5.agree).trans
      (keepA hE4.agree n (by simp [hskn, hnt, hna, hne, hnu1, hnu2]) hn)).trans hn3
  have hprod1 : neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat) *
      (1 - skipb k (fun j => C.aregs (q j)) I) ≤ 1 := by
    have h := Nat.mul_le_mul
      (neb_le_one ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat))
      (Nat.sub_le 1 (skipb k (fun j => C.aregs (q j)) I))
    simpa using h
  obtain ⟨D6, m6, hE6, hsk6, hm6⟩ :=
    reaches_mul (c := sk) (a := (.reg n)) (b := (.reg t)) (td := td) (ta := ta)
      (A := neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat))
      (B := 1 - skipb k (fun j => C.aregs (q j)) I) (T := T) (N := N)
      hsk
      (by
        intro r hr
        rcases Set.mem_insert_iff.1 hr with rfl | hr
        · exact fun h => hskn (by simpa using h)
        · intro h
          have hnr : n = r := by simpa using h
          have hr' : ta ≤ r := hr
          omega)
      (by
        intro r hr
        rcases Set.mem_insert_iff.1 hr with rfl | hr
        · exact fun h => hskt (by simpa using h.symm)
        · intro h
          have htr : t = r := by simpa using h
          have hr' : ta ≤ r := hr
          omega)
      (by simpa using hn5) (by simpa using ht5)
      (Or.inl (le_trans (neb_le_one _ _) h1T))
      (Or.inl (le_trans (Nat.sub_le 1 _) h1T))
      (Or.inl (le_trans hprod1 h1T))
      (le_trans (max_le hprod1 (max_le (neb_le_one _ _) (Nat.sub_le 1 _))) h1N)
  -- stage 7: `d := d + sk`
  have hAg6 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells C D6 := by
    have h1 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells C D1 :=
      hE1.agree.mono (wsD_sub dl td ta (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto)).1
    have h2 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells D1 D2 :=
      hE2.agree.mono (wsD_sub dl td ta (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto)).1
    have h3 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells D2 D3 :=
      hE3.agree.mono ((wsA_sub (L := [n, e, u1, u2]) (L' := [a, b, n, sk, t, e, u1, u2])
        td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).trans (wsA_le_wsD dl [a, b, n, sk, t, e, u1, u2] td ta)).1
    have h4 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells D3 D4 :=
      hE4.agree.mono ((wsA_sub (L := [sk, t, a, e, u1, u2]) (L' := [a, b, n, sk, t, e, u1, u2])
        td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).trans (wsA_le_wsD dl [a, b, n, sk, t, e, u1, u2] td ta)).1
    have h5 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells D4 D5 :=
      hE5.agree.mono (inc_addrD dl t [a, b, n, sk, t, e, u1, u2] td ta (by simp)).1
    have h6 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2] td ta).cells D5 D6 :=
      hE6.agree.mono (inc_addrD dl sk [a, b, n, sk, t, e, u1, u2] td ta (by simp)).1
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  have hd6 : D6.aregs d = Dv :=
    (keepD hAg6 d (not_mem_of_apartFrom hdfree) hd).trans eD
  obtain ⟨D7, m7, hE7, hd7, hm7⟩ :=
    Macro.reaches_addA (a := d) (b := .reg sk) (td := td) (ta := ta)
      (A := Dv) (B := neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat) *
        (1 - skipb k (fun j => C.aregs (q j)) I)) (T := T) (N := N)
      hd
      (by
        intro r hr
        rcases Set.mem_insert_iff.1 hr with rfl | hr
        · exact fun h => hdfree sk (by simp) (by simpa using h.symm)
        · intro h
          have hskr : sk = r := by simpa using h
          have hr' : ta ≤ r := hr
          omega)
      hd6 (by simpa using hsk6) (Or.inl (le_trans hprod1 h1T)) (le_trans hprod1 h1N)
  -- stage 8: `i := i + 1`
  have hAg7 : Agree (wsD dl [a, b, n, sk, t, e, u1, u2, d] td ta).cells C D7 :=
    (hAg6.mono (wsD_sub dl td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).1).trans
      (hE7.agree.mono (inc_addrD dl d [a, b, n, sk, t, e, u1, u2, d] td ta (by simp)).1)
  have hi7 : D7.aregs i = I :=
    (keepD hAg7 i (by
      have h1 : i ∉ [a, b, n, sk, t, e, u1, u2] := not_mem_of_apartFrom hifree
      have h2 : i ∉ [d] := by simpa using hdi
      simpa using List.not_mem_append h1 h2) hi).trans eI
  obtain ⟨D8, m8, hE8, hi8, hm8⟩ :=
    Macro.reaches_addA (a := i) (b := (.lit 1)) (td := td) (ta := ta)
      (A := I) (B := 1) (T := T) (N := N) hi
      (by
        intro r hr
        rcases Set.mem_insert_iff.1 hr with rfl | hr
        · intro h
          cases h
        · intro h
          cases h)
      hi7 (by simp) (Or.inl h1T) h1N
  have hdpost : D8.aregs d = Dv + neb ((C.mem (XAV + I)).toNat) ((C.mem (YAV + I)).toNat) *
      (1 - skipb k (fun j => C.aregs (q j)) I) :=
    (keepAddr (c := i) (x := d) (fun h => hdi h.symm) hd hE8.agree).trans hd7
  -- what the round leaves untouched
  have hAg8 : Agree (wsD dl ([a, b, n, sk, t, e, u1, u2, d, i]) td ta).cells C D8 :=
    (hAg7.mono (wsD_sub dl td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).1).trans
      (hE8.agree.mono (inc_addrD dl i ([a, b, n, sk, t, e, u1, u2, d, i]) td ta (by simp)).1)
  refine ⟨D8, m1 + (m2 + (m3 + (m4 + (m5 + (m6 + (m7 + m8)))))), ?_, hi8, hdpost, ?_, ?_, ?_, ?_, ?_⟩
  · -- the `Exec`
    exact .seq (hE1.enlarge (wsD_sub dl td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)))
      (.seq (hE2.enlarge (wsD_sub dl td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)))
        (.seq (hE3.enlarge ((wsA_sub (L := [n, e, u1, u2])
            (L' := [a, b, n, sk, t, e, u1, u2, d, i]) td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).trans
              (wsA_le_wsD dl [a, b, n, sk, t, e, u1, u2, d, i] td ta)))
          (.seq (hE4.enlarge ((wsA_sub (L := [sk, t, a, e, u1, u2])
            (L' := [a, b, n, sk, t, e, u1, u2, d, i]) td ta (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto)).trans (wsA_le_wsD dl [a, b, n, sk, t, e, u1, u2, d, i] td ta)))
            (.seq (hE5.enlarge (inc_addrD dl t ([a, b, n, sk, t, e, u1, u2, d, i]) td ta (by simp)))
              (.seq (hE6.enlarge (inc_addrD dl sk ([a, b, n, sk, t, e, u1, u2, d, i]) td ta (by simp)))
                (.seq (hE7.enlarge (inc_addrD dl d ([a, b, n, sk, t, e, u1, u2, d, i]) td ta (by simp)))
                  (hE8.enlarge (inc_addrD dl i ([a, b, n, sk, t, e, u1, u2, d, i]) td ta (by simp)))))))))
  · -- `XA`
    exact (keepD hAg8 XA (not_mem_of_apartFrom hXAfree) hXA).trans eXA
  · -- `YA`
    exact (keepD hAg8 YA (not_mem_of_apartFrom hYAfree) hYA).trans eYA
  · -- the wire registers
    intro j hj
    have hmem : q j ∉ [a, b, n, sk, t, e, u1, u2, d, i] := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h
      · exact hqfree j hj a (by simp) h
      · exact hqfree j hj b (by simp) h
      · exact hqfree j hj n (by simp) h
      · exact hqfree j hj sk (by simp) h
      · exact hqfree j hj t (by simp) h
      · exact hqfree j hj e (by simp) h
      · exact hqfree j hj u1 (by simp) h
      · exact hqfree j hj u2 (by simp) h
      · exact hqfree j hj d (by simp) h
      · exact hqfree j hj i (by simp) h
    exact keepD hAg8 (q j) hmem (hq j hj)
  · -- the memory
    funext v
    exact hAg8.mem v (notMemD (d := dl) (L := [a, b, n, sk, t, e, u1, u2, d, i]) (td := td) (ta := ta))
  · -- the steps
    simp only [diffRoundCost]
    omega

#print axioms reaches_diffRound

end Envelope.Diff

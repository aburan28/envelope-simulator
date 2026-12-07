module

public import SimPick
public import SimFlags

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 10000000

/-! Picking two basis words at once — `pickBoth`, `wsBoth`, `keepD_pick`,
`reaches_pickBoth`. -/

namespace Envelope.PickBoth

open Crypto Crypto.Asm Crypto.Asm.Arith Crypto.Prog
open Envelope.Pick Envelope.Flags

/-- The composed pick. Two consecutive `pickCode` invocations on shared scratches,
both reading from memory (read-only). -/
@[expose] public def pickBoth (k : ℕ) (q : ℕ → ℕ) (XA YA uX uY d a t : ℕ) (td ta : ℕ) :
    Code Empty Empty :=
  .seq (pickCode k q XA uX d a t td ta) (pickCode k q YA uY d a t td ta)

/-- The combined write set: `d`, both accumulators `uX, uY`, address scratches `a, t`,
no memory. -/
public def wsBoth (d uX uY a t td ta : ℕ) : WriteSet :=
  ⟨Crypto.Asm.cells (insert d (Set.Ici td))
      (insert uX (insert uY (insert a (insert t (Set.Ici ta))))) ∅, 0⟩

/-- `Envelope.Pick.ws d uX a t td ta ≤ wsBoth d uX uY a t td ta`. -/
public theorem ws_le_wsBoth_X (d uX uY a t td ta : ℕ) :
    Envelope.Pick.ws d uX a t td ta ≤ wsBoth d uX uY a t td ta := by
  refine ⟨fun c hc => ?_, le_rfl⟩
  cases c with | mk s n => cases s with
  | data =>
    simpa [Envelope.Pick.ws, wsBoth, data_mem_cells, Set.mem_insert_iff] using hc
  | addr =>
    simp only [Envelope.Pick.ws, wsBoth, addr_mem_cells, Set.mem_insert_iff,
      Set.mem_Ici] at hc ⊢
    rcases hc with h | h | h | h
    · subst h; exact Or.inl rfl
    · subst h; exact Or.inr (Or.inr (Or.inl rfl))
    · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  | mem =>
    simpa [Envelope.Pick.ws, wsBoth, mem_mem_cells] using hc

public theorem ws_le_wsBoth_Y (d uX uY a t td ta : ℕ) :
    Envelope.Pick.ws d uY a t td ta ≤ wsBoth d uX uY a t td ta := by
  refine ⟨fun c hc => ?_, le_rfl⟩
  cases c with | mk s n => cases s with
  | data =>
    simpa [Envelope.Pick.ws, wsBoth, data_mem_cells, Set.mem_insert_iff] using hc
  | addr =>
    simp only [Envelope.Pick.ws, wsBoth, addr_mem_cells, Set.mem_insert_iff,
      Set.mem_Ici] at hc ⊢
    rcases hc with h | h | h | h
    · subst h; exact Or.inr (Or.inl rfl)
    · subst h; exact Or.inr (Or.inr (Or.inl rfl))
    · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  | mem =>
    simpa [Envelope.Pick.ws, wsBoth, mem_mem_cells] using hc

/-- `Agree` for a single pick preserves registers `x ∉ [u, a, t]`, `x < ta`. We use
`Agree.aregs` directly (instead of the existing `keepD`, which takes the set-builder
`wsD` form, not the explicit-insert `Envelope.Pick.ws` form). -/
public theorem keepD_pick (d u a t td ta : ℕ) {C' D' : Store}
    (f : Agree (Envelope.Pick.ws d u a t td ta).cells C' D') :
    ∀ x, x ∉ ([u, a, t] : List ℕ) → x < ta → D'.aregs x = C'.aregs x := by
  intros x hx hlt
  refine f.aregs x ?_
  intro hmem
  simp only [Envelope.Pick.ws, addr_mem_cells, Set.mem_insert_iff, Set.mem_Ici] at hmem
  rcases hmem with h | h | h | h
  · exact hx (List.mem_cons.mpr (Or.inl h))
  · exact hx (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
  · exact hx (List.mem_cons.mpr
      (Or.inr (List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inl h))))))
  · exact (not_le.2 hlt).elim h

set_option maxHeartbeats 10000000 in
/-- `pickBoth` executes two consecutive `pickCode`s. The first writes `uX = pick q x`,
the second (on the unchanged registers `XA, YA, q j`) writes `uY = pick q y`; total
time `≤ (1 + k·R) + (1 + k·R)`. No memory is written. -/
public theorem reaches_pickBoth {m : ℕ} (x y : BitVec m)
    {k : ℕ} {q : ℕ → ℕ} {XA YA uX uY d a t td ta T N R : ℕ} {C : Store}
    -- Bases and inputs below the temp range `[td..)`; pick writes don't touch them.
    (hTDTA : td ≤ ta)
    (hXA : XA < td) (hYA : YA < td)
    -- Accumulator, address scratch, and data bounds.
    (huX : uX < ta) (huY : uY < ta) (huyX : uX ≠ uY)
    (ha : a < ta) (ht : t < ta)
    -- Bases stay out of every scratch + accumulator + data register.
    (hXAux : XA ≠ uX) (hXAuY : XA ≠ uY) (hXAa : XA ≠ a) (hXAt : XA ≠ t)
    (hYAux : YA ≠ uX) (hYAuY : YA ≠ uY) (hYAa : YA ≠ a) (hYAt : YA ≠ t)
    -- Inputs (q j) also stay clear of the accumulator + scratches + data buffer.
    (hXuXq : ∀ j, j < k → q j ≠ uX ∧ q j ≠ a ∧ q j ≠ t)
    (hYuYq : ∀ j, j < k → q j ≠ uY ∧ q j ≠ a ∧ q j ≠ t)
    -- Shared scratch disjointness (kept separate to keep `reaches_pick`'s shape short).
    (hXuXa : uX ≠ a) (hXuXt : uX ≠ t)
    (hYuYa : uY ≠ a) (hYuYt : uY ≠ t)
    (hat : a ≠ t)
    (hq : ∀ j, j < k → q j < td)
    (hqv : ∀ j, j < k → C.aregs (q j) < m)
    (eXA : C.aregs XA = XA) (eYA : C.aregs YA = YA)
    (holdsX : HoldsBits C XA x) (holdsY : HoldsBits C YA y)
    (hqc : ∀ j, j < k → Cheap T (C.aregs (q j)))
    (hqn : ∀ j, j < k → C.aregs (q j) ≤ N)
    (hk : k ≤ 3) (h4 : 4 ≤ N) (hNT : N ≤ T)
    (hR : ∀ j, j < k → wireCost j q XA uX a t td ta T N ≤ R)
    (hRY : ∀ j, j < k → wireCost j q YA uY a t td ta T N ≤ R) :
    (pickBoth k q XA YA uX uY d a t td ta).Reaches
      (wsBoth d uX uY a t td ta) C fun D n =>
      D.aregs uX =
        (Crypto.pick (fun j : Fin k => ⟨C.aregs (q j), hqv j (Fin.isLt j)⟩) x).toNat ∧
      D.aregs uY =
        (Crypto.pick (fun j : Fin k => ⟨C.aregs (q j), hqv j (Fin.isLt j)⟩) y).toNat ∧
      n ≤ (1 + k * R) + (1 + k * R) := by
  -- Bridge `X < td ≤ ta`.
  have hXATA : XA < ta := lt_of_lt_of_le hXA hTDTA
  have hYATA : YA < ta := lt_of_lt_of_le hYA hTDTA
  have hqTA : ∀ j, j < k → q j < ta := fun j hj => lt_of_lt_of_le (hq j hj) hTDTA
  -- First pick: uX from memory at XA.
  obtain ⟨D₁, n₁, hE₁, hD₁, hn₁⟩ :=
    reaches_pick (C := C) (k := k) (q := q) (A := XA) (u := uX) (d := d) (a := a) (t := t)
      (td := td) (ta := ta) (T := T) (N := N) (R := R)
      (m := m) (x := x)
      hk hXATA eXA huX ha ht hqTA hqv
      ⟨hXAux, hXAa, hXAt⟩
      hXuXq
      ⟨hXuXa, hXuXt, hat⟩
      holdsX hqc hqn h4 hNT hR
  -- D₁ preserves memory (no memory cells written by pick).
  have hmemD₁ : ∀ x, D₁.mem x = C.mem x := fun x =>
    hE₁.agree.mem x (by
      simp [wsD, cellsD, Envelope.Pick.ws, Set.mem_union, Set.mem_insert_iff,
        Set.mem_empty_iff_false])
  -- XA, YA preserved by the first pick (all lie below ta and outside
  -- `[uX, a, t]`).
  have hXAD₁ : D₁.aregs XA = XA := by
    -- keepD_pick applied to XA, with `XA ∉ [uX, a, t]` from the disequalities.
    -- (pick1's write set is `{uX, a, t}` — `uY` is untouched, so the disequality
    --  `hXAuY : XA ≠ uY` doesn't appear here.)
    refine ((keepD_pick d uX a t td ta hE₁.agree XA ?_ hXATA) : D₁.aregs XA = C.aregs XA) |>.trans eXA
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hXAux h
    · rcases List.mem_cons.1 h with h | h
      · exact hXAa h
      · rcases List.mem_cons.1 h with h | h
        · exact hXAt h
        · exact absurd h (by simp)
  have hYAD₁ : D₁.aregs YA = YA := by
    -- (pick1's write set is `{uX, a, t}` — YA, uY, d untouched.)
    refine ((keepD_pick d uX a t td ta hE₁.agree YA ?_ hYATA) : D₁.aregs YA = C.aregs YA) |>.trans eYA
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hYAux h
    · rcases List.mem_cons.1 h with h | h
      · exact hYAa h
      · rcases List.mem_cons.1 h with h | h
        · exact hYAt h
        · exact absurd h (by simp)
  -- q j preserved (each `q j ∉ [uX, a, t]`).
  have hqD₁ : ∀ j, j < k → D₁.aregs (q j) = C.aregs (q j) := by
    intro j hj
    refine ((keepD_pick d uX a t td ta hE₁.agree (q j) ?_ (hqTA j hj)) :
      D₁.aregs (q j) = C.aregs (q j))
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact (hXuXq j hj).1 h
    · rcases List.mem_cons.1 h with h | h
      · exact (hXuXq j hj).2.1 h
      · rcases List.mem_cons.1 h with h | h
        · exact (hXuXq j hj).2.2 h
        · exact absurd h (by simp)
  -- HoldsBits and address register values propagate to D₁'s stored values.
  have holdsX₁ : HoldsBits D₁ XA x := fun i hi => by
    rw [hmemD₁]; exact holdsX i hi
  have holdsY₁ : HoldsBits D₁ YA y := fun i hi => by
    rw [hmemD₁]; exact holdsY i hi
  have hqcD₁ : ∀ j, j < k → Cheap T (D₁.aregs (q j)) := fun j hj => by
    rw [hqD₁ j hj]; exact hqc j hj
  have hqnD₁ : ∀ j, j < k → D₁.aregs (q j) ≤ N := fun j hj => by
    rw [hqD₁ j hj]; exact hqn j hj
  -- Bridge `hqv/hqc/hqn` from `D₁.aregs` to `C.aregs` (via `hqD₁`).
  have hqvD₁ : ∀ j, j < k → D₁.aregs (q j) < m := fun j hj => by
    rw [hqD₁ j hj]; exact hqv j hj
  -- Second pick: uY from memory at YA on store D₁.
  obtain ⟨D₂, n₂, hE₂, hD₂, hn₂⟩ :=
    reaches_pick (C := D₁) (k := k) (q := q) (A := YA) (u := uY) (d := d) (a := a) (t := t)
      (td := td) (ta := ta) (T := T) (N := N) (R := R)
      (m := m) (x := y)
      hk hYATA hYAD₁ huY ha ht hqTA hqvD₁
      ⟨hYAuY, hYAa, hYAt⟩
      hYuYq
      ⟨hYuYa, hYuYt, hat⟩
      holdsY₁ hqcD₁ hqnD₁ h4 hNT hRY
  -- Compose via Code.Exec.seq with the write-set enlargement.
  refine ⟨D₂, n₁ + n₂, ?_, ?_, ?_, ?_⟩
  · -- The Exec.
    exact Code.Exec.seq
      (hE₁.enlarge (ws_le_wsBoth_X d uX uY a t td ta))
      (hE₂.enlarge (ws_le_wsBoth_Y d uX uY a t td ta))
  · -- D₂.aregs uX = D₁.aregs uX (preserved by pick2) = (pick q x).toNat
    have hpreserve : D₂.aregs uX = D₁.aregs uX := by
      refine ((keepD_pick d uY a t td ta hE₂.agree uX ?_ huX) :
        D₂.aregs uX = D₁.aregs uX)
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · subst h; exact huyX rfl
      · rcases List.mem_cons.1 h with h | h
        · subst h; exact hXuXa rfl
        · rcases List.mem_cons.1 h with h | h
          · subst h; exact hXuXt rfl
          · exact absurd h (by simp)
    rw [hpreserve]; exact hD₁
  · -- D₂.aregs uY = (Crypto.pick (... C.aregs (q ↑j) ...) y).toNat
    -- (set by the second pick). Bridge: `hD₂` uses `D₁.aregs (q j)` while the
    --  goal wants `C.aregs (q j)`. The values are equal by `hqD₁`. The
    --  `Fin` values attach possibly-different bound-proofs but agree on `val`;
    --  `Fin.ext` lifts to `Fin`-equality, hence the two `Crypto.pick`s
    --  are equal, hence their `toNat`s agree, hence `hD₂` matches the goal.
    have hpick_bv_eq : Crypto.pick
        (fun j : Fin k => ⟨D₁.aregs (q ↑j), hqvD₁ j (Fin.isLt j)⟩) y =
      Crypto.pick
        (fun j : Fin k => ⟨C.aregs (q ↑j), hqv j (Fin.isLt j)⟩) y := by
      refine congrArg (fun f => Crypto.pick f y) ?_
      funext j; exact Fin.ext (hqD₁ j (Fin.isLt j))
    have hpick_nat_eq :
        (Crypto.pick (fun j : Fin k => ⟨D₁.aregs (q ↑j), hqvD₁ j (Fin.isLt j)⟩) y).toNat =
        (Crypto.pick (fun j : Fin k => ⟨C.aregs (q ↑j), hqv j (Fin.isLt j)⟩) y).toNat :=
      congrArg BitVec.toNat hpick_bv_eq
    exact hD₂.trans hpick_nat_eq
  · -- n₁ + n₂ ≤ (1 + k·R) + (1 + k·R).
    have hn₁' : n₁ ≤ 1 + k * R := hn₁
    have hn₂' : n₂ ≤ 1 + k * R := hn₂
    omega

#print axioms reaches_pickBoth

end Envelope.PickBoth

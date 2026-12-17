import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem exists_list_of_forall_mem_finset {α β : Type*} (P : Finset α) (Q : β → Prop) (R : α → β → Prop)
    (h : ∀ x ∈ P, ∃ M, Q M ∧ R x M) : ∃ L : List β, (∀ M ∈ L, Q M) ∧ ∀ x ∈ P, ∃ M ∈ L, R x M := by
  classical
  have h' : ∀ x : {x // x ∈ P}, ∃ M, Q M ∧ R x.1 M := fun x => h x.1 x.2
  choose f hf using h'
  refine ⟨P.attach.toList.map f, ?_, ?_⟩
  · intro M hM
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hM
    exact (hf x).1
  · intro x hx
    exact ⟨f ⟨x, hx⟩, List.mem_map.2 ⟨⟨x, hx⟩, by simp, rfl⟩, (hf ⟨x, hx⟩).2⟩

theorem exists_index_lt_of_marking_list (hstep : IndexDecreaseOfMarking) (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (hX : X.IsAdmissible) (V : ℕ) (k : ℕ) :
    ∀ (L : List (CellFamily n r)), L.length = k → ∀ s : WeightedPointConfig n r, s.IsAdapted X → s.IsSimplicial →
    (∀ i S, s.IsSimplex i S → X.index i s.c S ≤ V) →
    (∀ M ∈ L, IsCompatibleBoxSelection X s M) → (∀ i S, s.IsSimplex i S → X.index i s.c S = V → ∃ M ∈ L, Marks M i S) →
    ∃ s' : WeightedPointConfig n r, s'.IsAdapted X ∧ s'.IsSimplicial ∧ ∀ i S, s'.IsSimplex i S → X.index i s'.c S < V := by
  induction k with
  | zero =>
    intro L hk s h1 h2 hV _ hm
    refine ⟨s, h1, h2, fun i S hS => lt_of_le_of_ne (hV i S hS) fun he => ?_⟩
    obtain ⟨M, hM, -⟩ := hm i S hS he
    rw [List.length_eq_zero_iff.1 hk] at hM
    simp at hM
  | succ k ih =>
    intro L hk s h1 h2 hV hL hm
    match L, hk with
    | M :: L, hk =>
      obtain ⟨s', Φ, h1', h2', hΦ, hS'⟩ := hstep n r X s M hX h1 h2 (hL M (by simp))
      refine ih (L.map Φ) (by simpa using hk) s' h1' h2' ?_ ?_ ?_
      · intro i S hS
        obtain ⟨ρ, hρ, hle, -, -⟩ := hS' i S hS
        exact hle.trans (hV i ρ hρ)
      · intro M' hM'
        obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.1 hM'
        exact hΦ M₀ (hL M₀ (by simp [hM₀]))
      · intro i S hS he
        obtain ⟨ρ, hρ, hle, hlt, hmk⟩ := hS' i S hS
        have hρV : X.index i s.c ρ = V := le_antisymm (hV i ρ hρ) (he ▸ hle)
        obtain ⟨M₀, hM₀, hmarks⟩ := hm i ρ hρ hρV
        rcases List.mem_cons.1 hM₀ with rfl | hM₀'
        · exact absurd (hlt hmarks) (by omega)
        · exact ⟨Φ M₀, List.mem_map.2 ⟨M₀, hM₀', rfl⟩,
            hmk (by omega) M₀ (hL M₀ hM₀) hmarks⟩

theorem indexReduction_of_indexDecreaseOfMarking (hstep : IndexDecreaseOfMarking) (h42 : ExistsMarkingOfIndexGeTwo) : IndexReduction := by
  classical
  intro n r X s V hX h1 h2 hV2 hV
  obtain ⟨L, hL1, hL2⟩ := exists_list_of_forall_mem_finset (α := (i : Fin n) × Finset (RatVec (r i))) (β := CellFamily n r)
    ((Finset.univ.sigma fun i => (s.A i).powerset).filter
      fun x : (i : Fin n) × Finset (RatVec (r i)) => s.IsSimplex x.1 x.2 ∧ X.index x.1 s.c x.2 = V)
    (fun M => IsCompatibleBoxSelection X s M) (fun x M => Marks M x.1 x.2) (by
      intro x hx
      obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact h42 n r X s hX h1 h2 x.1 x.2 hx1 (by omega))
  refine exists_index_lt_of_marking_list hstep n r X hX V L.length L rfl s h1 h2 hV hL1 ?_
  intro i S hS he
  exact hL2 ⟨i, S⟩ (Finset.mem_filter.2
    ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_powerset.2 hS.1⟩, hS, he⟩)

theorem hasCompatibleUnimodularTriangulation_of_index_le (hfin : SimplexIndexNeZero) (hHasTriangulationOfIndexOne : HasTriangulationOfIndexOne) (hred : IndexReduction) (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r)
    (hX : X.IsAdmissible) (V : ℕ) : ∀ s : WeightedPointConfig n r, s.IsAdapted X → s.IsSimplicial →
    (∀ i S, s.IsSimplex i S → X.index i s.c S ≤ V) → X.HasCompatibleUnimodularTriangulation := by
  induction V with
  | zero =>
    intro s h1 h2 hV
    exact hHasTriangulationOfIndexOne n r X s hX h1 h2 fun i S hS =>
      absurd (Nat.le_zero.1 (hV i S hS)) (hfin n r X s hX h1 h2 i S hS)
  | succ V ih =>
    intro s h1 h2 hV
    by_cases h : 2 ≤ V + 1
    · obtain ⟨s', h1', h2', hlt⟩ := hred n r X s (V + 1) hX h1 h2 h hV
      exact ih s' h1' h2' fun i S hS => Nat.lt_succ_iff.1 (hlt i S hS)
    · refine hHasTriangulationOfIndexOne n r X s hX h1 h2 fun i S hS => ?_
      have := hV i S hS
      have := hfin n r X s hX h1 h2 i S hS
      omega

theorem admissibleHasUnimodularTriangulation_of_indexReduction (hExistsWeightedPointConfig : ExistsWeightedPointConfig) (h34 : ExistsGenericWeights) (hfin : SimplexIndexNeZero) (hHasTriangulationOfIndexOne : HasTriangulationOfIndexOne) (hred : IndexReduction) : AdmissibleHasUnimodularTriangulation := by
  intro n r X hX
  obtain ⟨s₀, hs₀⟩ := hExistsWeightedPointConfig n r X hX
  obtain ⟨w', h1, h2, -⟩ := h34 n r X s₀ hX hs₀
  refine hasCompatibleUnimodularTriangulation_of_index_le hfin hHasTriangulationOfIndexOne hred n r X hX
    (Finset.univ.sup fun i => (s₀.A i).powerset.sup fun S => X.index i s₀.c S) _ h1 h2 ?_
  intro i S hS
  exact (Finset.le_sup (f := fun S => X.index i s₀.c S) (Finset.mem_powerset.2 hS.1)).trans
    (Finset.le_sup (f := fun i => (s₀.A i).powerset.sup fun S => X.index i s₀.c S) (Finset.mem_univ i))

theorem knudsenMumfordWaterman_of_admissibleHasUnimodularTriangulation (hin : IsAdmissibleOfIsConeComplex) (hout : ExistsIntegralTriangulationOfRational) (hq : AdmissibleHasUnimodularTriangulation) : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman :=
  fun n r V ℓ le g h => hout n r V ℓ le g h (hq n r _ (hin n r V ℓ le g h))

theorem knudsenMumfordWaterman_of_indexDecreaseOfMarking (hin : IsAdmissibleOfIsConeComplex) (hout : ExistsIntegralTriangulationOfRational) (hExistsWeightedPointConfig : ExistsWeightedPointConfig) (h34 : ExistsGenericWeights) (hfin : SimplexIndexNeZero)
    (hHasTriangulationOfIndexOne : HasTriangulationOfIndexOne) (h42 : ExistsMarkingOfIndexGeTwo) (hstep : IndexDecreaseOfMarking) : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman :=
  knudsenMumfordWaterman_of_admissibleHasUnimodularTriangulation hin hout (admissibleHasUnimodularTriangulation_of_indexReduction hExistsWeightedPointConfig h34 hfin hHasTriangulationOfIndexOne (indexReduction_of_indexDecreaseOfMarking hstep h42))

end Desingularization.SemistableReduction.RationalConeComplexes

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvariantField
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSeparable_of_coeff_mem {F : IntermediateField k K} {f : Polynomial K} {t : K} (hs : f.Separable)
    (ht : f.eval t = 0) (hc : ∀ n, f.coeff n ∈ F) : IsSeparable F t := by
  obtain ⟨g, hg⟩ : ∃ g : Polynomial F, g.map (algebraMap F K) = f := by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  have hgs : g.Separable := by rw [← Polynomial.separable_map (algebraMap F K), hg]; exact hs
  have hr : Polynomial.aeval t g = 0 := by
    rw [← Polynomial.eval_map_algebraMap, hg, ht]
  exact hgs.of_dvd (minpoly.dvd F t hr)

theorem exists_finset_subset_adjoin {X : Set K} (C : Finset K)
    (hC : ∀ c ∈ C, c ∈ IntermediateField.adjoin k X) :
    ∃ U : Finset K, (U : Set K) ⊆ X ∧ ∀ c ∈ C, c ∈ IntermediateField.adjoin k (U : Set K) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a C ha ih =>
    obtain ⟨U, hU, hU'⟩ := ih (fun c hc => hC c (Finset.mem_insert_of_mem hc))
    obtain ⟨V, hV, hV'⟩ := IntermediateField.exists_finset_of_mem_adjoin (hC a (Finset.mem_insert_self _ _))
    refine ⟨U ∪ V, by simp [hU, hV], ?_⟩
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact IntermediateField.adjoin.mono _ _ _ (by simp) hV'
    · exact IntermediateField.adjoin.mono _ _ _ (by simp) (hU' c hc)

theorem exists_finset_isSeparable_adjoin_union [Algebra.EssFiniteType k K] (L : IntermediateField k K) (S : Set K)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin L S) K) :
    ∃ T : Finset K, (T : Set K) ⊆ L ∧
      Algebra.IsSeparable (IntermediateField.adjoin k ((T : Set K) ∪ S)) K := by
  classical
  obtain ⟨T0, hT0⟩ := IntermediateField.fg_top k K
  set E := IntermediateField.adjoin L S
  let Cf : Finset K := T0.biUnion fun t => (minpoly E t).coeffs.image (fun c : E => (c : K))
  have hCf : ∀ c ∈ Cf, c ∈ IntermediateField.adjoin k ((L : Set K) ∪ S) := by
    intro c hc
    simp only [Cf, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨t, -, c', -, rfl⟩ := hc
    rw [← IntermediateField.restrictScalars_adjoin]
    exact (IntermediateField.mem_restrictScalars _).2 c'.2
  obtain ⟨U, hU, hU'⟩ := exists_finset_subset_adjoin Cf hCf
  refine ⟨U.filter (· ∈ L), by intro x hx; simp at hx; exact hx.2, ?_⟩
  set E' := IntermediateField.adjoin k (((U.filter (· ∈ L)) : Set K) ∪ S)
  have hUE : IntermediateField.adjoin k (U : Set K) ≤ E' := by
    apply IntermediateField.adjoin.mono
    intro x hx
    by_cases h : x ∈ L
    · left; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hx, h⟩)
    · right
      rcases hU hx with h' | h'
      · exact absurd h' h
      · exact h'
  have hsepT : ∀ t ∈ T0, IsSeparable E' t := by
    intro t ht
    apply isSeparable_of_coeff_mem (f := (minpoly E t).map (algebraMap E K))
    · exact Polynomial.Separable.map (Algebra.IsSeparable.isSeparable E t)
    · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
    · intro n
      rw [Polynomial.coeff_map]
      by_cases h0 : (minpoly E t).coeff n = 0
      · rw [h0, map_zero]; exact zero_mem _
      · apply hUE; apply hU'
        simp only [Cf, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨t, ht, _, Polynomial.coeff_mem_coeffs h0, rfl⟩
  rw [← separableClosure.eq_top_iff, ← (IntermediateField.restrictScalars_injective k).eq_iff,
    IntermediateField.restrictScalars_top, eq_top_iff, ← hT0, IntermediateField.adjoin_le_iff]
  intro t ht
  exact (IntermediateField.mem_restrictScalars _).2 ((mem_separableClosure_iff).2 (hsepT t ht))

section
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def invertWhere {ι : Type*} (x : ι → E) (b : ι → Bool) : ι → E := fun i => if b i then (x i)⁻¹ else x i

theorem adjoin_range_invertWhere {ι : Type*} (x : ι → E) (b : ι → Bool) :
    IntermediateField.adjoin F (Set.range (invertWhere x b)) = IntermediateField.adjoin F (Set.range x) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := IntermediateField.subset_adjoin F (Set.range x) ⟨i, rfl⟩
    unfold invertWhere; split_ifs
    · exact inv_mem h
    · exact h
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := IntermediateField.subset_adjoin F (Set.range (invertWhere x b)) ⟨i, rfl⟩
    by_cases hb : b i
    · have : x i = (invertWhere x b i)⁻¹ := by simp [invertWhere, hb]
      rw [this]; exact inv_mem h
    · have : x i = invertWhere x b i := by simp [invertWhere, hb]
      rw [this]; exact h

theorem isTranscendenceBasis_invertWhere {ι : Type*} [Finite ι] (x : ι → E) (b : ι → Bool) (hx : IsTranscendenceBasis F x) :
    IsTranscendenceBasis F (invertWhere x b) := by
  have h1 : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).2 hx.isAlgebraic
  have h2 : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range (invertWhere x b))) E := by
    rw [adjoin_range_invertWhere]; exact h1
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range (invertWhere x b))) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 h2
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F (invertWhere x b) hx.lift_cardinalMk_eq_trdeg.le

end

theorem exists_algebraicIndependent_weight_le_one_separating [PerfectField k] (T : Finset K) (w : K → ℝ) (hw : ∀ y, 1 < w y → w y⁻¹ ≤ 1) :
    ∃ (m : ℕ) (q : Fin m → K), (∀ a, q a ∈ IntermediateField.adjoin k (T : Set K)) ∧
      (∀ a, w (q a) ≤ 1) ∧ AlgebraicIndependent k q ∧
      ∀ y ∈ IntermediateField.adjoin k (T : Set K), IsSeparable (IntermediateField.adjoin k (Set.range q)) y := by
  classical
  set L' := IntermediateField.adjoin k (T : Set K)
  have : Algebra.EssFiniteType k L' :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset T)
  obtain ⟨Q, hQ, hQs⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L'
  let x : Q → L' := (↑)
  let b : Q → Bool := fun i => decide (1 < w ((x i : L') : K))
  have hx' : IsTranscendenceBasis k (invertWhere x b) := isTranscendenceBasis_invertWhere x b hQ
  have had : IntermediateField.adjoin k (Set.range (invertWhere x b)) =
      IntermediateField.adjoin k (Q : Set L') := by
    rw [adjoin_range_invertWhere]; congr 1; ext z; simp [x]
  have hsep' : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (invertWhere x b))) L' := by
    rw [had]; exact hQs
  set F0 := IntermediateField.adjoin k (Set.range (invertWhere x b))
  let e := Q.equivFin
  let q : Fin Q.card → K := fun a => ((invertWhere x b (e.symm a) : L') : K)
  have hrange : Set.range q = L'.val '' Set.range (invertWhere x b) := by
    ext z; constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨e.symm a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨e i, by simp [q]⟩
  refine ⟨Q.card, q, fun a => (invertWhere x b (e.symm a)).2, ?_, ?_, ?_⟩
  · intro a
    simp only [q, invertWhere]
    split_ifs with h
    · rw [IntermediateField.coe_inv]; exact hw _ (by simpa [b] using h)
    · simpa [b] using h
  · exact (hx'.1.map' (f := L'.val) Subtype.val_injective).comp e.symm e.symm.injective
  · intro y hy
    have hs : IsSeparable F0 (⟨y, hy⟩ : L') := by
      haveI := hsep'; exact Algebra.IsSeparable.isSeparable F0 _
    let φ : F0 →+* K := (L'.val : L' →+* K).comp (algebraMap F0 L')
    apply isSeparable_of_coeff_mem (f := (minpoly F0 (⟨y, hy⟩ : L')).map φ)
    · exact Polynomial.Separable.map hs
    · calc ((minpoly F0 (⟨y, hy⟩ : L')).map φ).eval y
            = (minpoly F0 (⟨y, hy⟩ : L')).eval₂ φ y := Polynomial.eval_map _ _
          _ = (L'.val : L' →+* K) ((minpoly F0 (⟨y, hy⟩ : L')).eval₂ (algebraMap F0 L') ⟨y, hy⟩) :=
            by rw [Polynomial.hom_eval₂]; rfl
          _ = 0 := by rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]
    · intro n
      rw [Polynomial.coeff_map, hrange, ← IntermediateField.adjoin_map]
      exact (IntermediateField.mem_map _).2 ⟨_, ((minpoly F0 (⟨y, hy⟩ : L')).coeff n).2, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis

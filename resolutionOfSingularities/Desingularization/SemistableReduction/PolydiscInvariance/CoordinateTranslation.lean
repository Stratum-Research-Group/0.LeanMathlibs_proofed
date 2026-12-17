import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

lemma mem_spanIn_singleton_one_iff {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (f : K) :
    f ∈ Desingularization.LogRegularModels.spanIn R ({1} : Set K) ↔ f ∈ R := by
  unfold Desingularization.LogRegularModels.spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Algebra.smul_def]
  · intro h
    exact ⟨⟨f, h⟩, by simp [Algebra.smul_def]⟩

lemma hasCoeffsIn_one_add_X {K : Type u} [Field K] [Algebra k K] {σ : Type} [DecidableEq σ] (R : Subalgebra k K) (j : σ) :
    HasCoeffsIn (R : Set K) (1 + X j : MvPowerSeries σ K) := by
  intro d
  simp only [map_add, coeff_one, coeff_X]
  split_ifs <;> simp [R.zero_mem, R.add_mem, R.one_mem]

lemma hasCoeffsIn_X {K : Type u} [Field K] [Algebra k K] {σ : Type} [DecidableEq σ] (R : Subalgebra k K) (j : σ) :
    HasCoeffsIn (R : Set K) (X j : MvPowerSeries σ K) := by
  intro d
  simp only [coeff_X]
  split_ifs <;> simp [R.one_mem, R.zero_mem]

def boundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) : Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R' => Desingularization.LogRegularModels.spanIn R' {∏ i, C.x i}

theorem exists_isCoordinateBall_of_logCoordinates (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hS : LogCharts.LogCoordSeparatingTranscendenceBasis k) {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K}
    (C : LogCoordinateSystem η) (L : Desingularization.LogRegularModels.LogCoordinates C.R (boundaryIdeal C C.R)) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d)
    (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i)) (hy : ∀ i, L.y i = C.y (Fin.cast hc i))
    (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ q : SeriesAlgHom k K C.CoordinateIndex, IsCoordinateBall k q C.coord C.isMonomialIndex ∧ C.PreservesChart q := by
  obtain ⟨τ, h0, hτ, hkeep⟩ := (hT K (boundaryIdeal C) C.R C.pt L).1 1
  have hsep := (hS K (boundaryIdeal C) C.R C.pt L).2
  rcases L with ⟨r', c', d', e, Q, y, W, _, _, _, _, _, _, _, _⟩
  simp only at hr hc hd he hy hW τ h0 hτ hkeep hsep
  subst hr hc hd
  simp only [Fin.cast_eq_self] at he hy hW
  have ht : (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) = C.coord := by
    funext i
    rcases i with i | i | i <;> simp [LogCoordinateSystem.coord, he, hy, hW]
  rw [ht] at hsep
  refine ⟨τ, ⟨h0, fun f => Algebra.IsSeparable.isSeparable _ f, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [C.dim]; simp [LogCoordinateSystem.CoordinateIndex, Fintype.card_sum]; ring
  · intro i
    rcases i with i | i | i
    · simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, he] using hτ.1 i
    · simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, hy] using hτ.2.1 i
    · simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, hW] using hτ.2.2 i
  · intro i hi
    rcases i with i | i | i
    · simpa [LogCoordinateSystem.coord] using C.x_ne i
    · simp [LogCoordinateSystem.isMonomialIndex] at hi
    · simp [LogCoordinateSystem.isMonomialIndex] at hi
  · exact hkeep C.R.one_mem
  · intro i
    refine ⟨1 + X (Sum.inl i), hasCoeffsIn_one_add_X C.R _, by simp, ?_⟩
    simpa [he] using hτ.1 i

section
variable {K : Type u} [Field K] [Algebra k K] {σ τ : Type} [Finite σ]

noncomputable def subst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : SeriesAlgHom k K σ) : SeriesAlgHom k K τ :=
  ((substAlgHom (R := K) (S := K) (hasSubst_of_constantCoeff_zero hc)).restrictScalars k).comp q

lemma subst_apply (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : SeriesAlgHom k K σ) (f : K) :
    subst c hc q f = MvPowerSeries.subst c (q f) := by
  simp [subst]

lemma constantCoeff_subst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (MvPowerSeries.subst c F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h2 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  rw [h1, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc h2]
  simp

lemma isDeformation_subst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : SeriesAlgHom k K σ) (hq : IsDeformation q) :
    IsDeformation (subst c hc q) := by
  intro f
  rw [subst_apply, constantCoeff_subst c hc, hq f]

lemma hasCoeffsIn_subst (hA : CoeffSpanProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R : Set K) (MvPowerSeries.subst c F) := by
  have h1 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R ({1} : Set K)) F := fun d => (mem_spanIn_singleton_one_iff R _).2 (hF d)
  have := hA.coefIn_subst (R := R) (S := ({1} : Set K)) (c := c) (fun i => ⟨hcR i, hc i⟩) h1
  exact fun d => (mem_spanIn_singleton_one_iff R _).1 (this d)

lemma preservesCoeffs_subst (hA : CoeffSpanProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : SeriesAlgHom k K σ)
    (hq : PreservesCoeffs q (R : Set K)) : PreservesCoeffs (subst c hc q) (R : Set K) := by
  intro f hf
  rw [subst_apply]
  exact hasCoeffsIn_subst hA c hc hcR (hq f hf)

lemma mapsToUnitMultiple_subst (hA : CoeffSpanProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : SeriesAlgHom k K σ) {m : K}
    (hq : MapsToUnitMultiple (R : Set K) q m) : MapsToUnitMultiple (R : Set K) (subst c hc q) m := by
  obtain ⟨u, hu, hu1, hqm⟩ := hq
  have ha := hasSubst_of_constantCoeff_zero hc
  refine ⟨MvPowerSeries.subst c u, hasCoeffsIn_subst hA c hc hcR hu, by rw [constantCoeff_subst c hc, hu1], ?_⟩
  rw [subst_apply, hqm, subst_mul ha, subst_C]
end

lemma subst_one {K : Type u} [Field K] {σ τ : Type} [Finite σ] (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) : MvPowerSeries.subst c (1 : MvPowerSeries σ K) = 1 := by
  rw [← coe_substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc), map_one]

theorem exists_isCoordinateTranslation_of_isCoordinateBall (hA : CoeffSpanProperties k) {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)
    (q : SeriesAlgHom k K C.CoordinateIndex) (hq : IsCoordinateBall k q C.coord C.isMonomialIndex) (hk : C.PreservesChart q) (l : C.CoordinateIndex) :
    ∃ α : SeriesAlgHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesChart α := by
  let c : C.CoordinateIndex → MvPowerSeries Unit K := fun i => if i = l then X () else 0
  have hc : ∀ i, constantCoeff (c i) = 0 := by
    intro i; by_cases h : i = l <;> simp [c, h]
  have hcR : ∀ i, HasCoeffsIn (C.R : Set K) (c i) := by
    intro i; by_cases h : i = l
    · simp only [c, h, if_true]; exact hasCoeffsIn_X C.R ()
    · simp only [c, h, if_false]; intro d; simp [C.R.zero_mem]
  refine ⟨subst c hc q, ⟨isDeformation_subst c hc q hq.1, ?_⟩, preservesCoeffs_subst hA c hc hcR q hk.1,
    fun i => mapsToUnitMultiple_subst hA c hc hcR q (hk.2 i)⟩
  intro i
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 := subst_one c hc
  rw [subst_apply, hq.2.2.2.1 i]
  by_cases h : i = l
  · subst h
    rw [if_pos rfl]
    cases C.isMonomialIndex i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h1]
  · rw [if_neg h]
    cases C.isMonomialIndex i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h, h1]

end Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter

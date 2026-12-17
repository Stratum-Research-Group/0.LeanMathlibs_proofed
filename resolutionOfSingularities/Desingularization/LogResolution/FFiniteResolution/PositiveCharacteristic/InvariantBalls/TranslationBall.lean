import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

lemma mem_spanIn_singleton_one_iff {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (f : K) :
    f ∈ spanIn R ({1} : Set K) ↔ f ∈ R := by
  unfold spanIn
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

def boundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) : IdealSheaf k K :=
  fun R' => spanIn R' {∏ i, C.x i}

theorem exists_isTranslationBall_of_logCoordinates (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hS : LogCharts.LogCoordIsPBasis k) {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K}
    (C : LogRegularLocalRing η) (L : LogCoordinates C.R (boundaryIdeal C C.R)) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d)
    (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i)) (hy : ∀ i, L.y i = C.y (Fin.cast hc i))
    (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ q : PowerSeriesHom k K C.CoordinateIndex, IsTranslationBall k q C.coord C.isLogCoord ∧ C.PreservesRingAndMonomials q := by
  obtain ⟨τ, h0, hτ, hkeep⟩ := (hT K (boundaryIdeal C) C.R C.pt L).1 1
  have hsep := (hS K (boundaryIdeal C) C.R C.pt L).2
  rcases L with ⟨r', c', d', e, Q, y, W, _, _, _, _, _, _, _, _⟩
  simp only at hr hc hd he hy hW τ h0 hτ hkeep hsep
  subst hr hc hd
  simp only [Fin.cast_eq_self] at he hy hW
  have ht : (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) = C.coord := by
    funext i
    rcases i with i | i | i <;> simp [LogRegularLocalRing.coord, he, hy, hW]
  rw [ht] at hsep
  refine ⟨τ, ⟨h0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨C.dim.1, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
    obtain ⟨a, ha, -⟩ := hsep f
    rw [ha]
    apply Subring.sum_mem; intro I _
    apply Subring.mul_mem
    · apply Subring.prod_mem; intro i _; apply Subring.pow_mem
      exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨a I, Algebra.mem_top, rfl⟩)
  · have hcard : Fintype.card C.CoordinateIndex = C.r + C.c + C.d := by simp [LogRegularLocalRing.CoordinateIndex, Fintype.card_sum]; ring
    rw [hcard]; exact C.dim
  · intro i
    rcases i with i | i | i
    · simpa [LogRegularLocalRing.coord, LogRegularLocalRing.isLogCoord, he] using hτ.1 i
    · simpa [LogRegularLocalRing.coord, LogRegularLocalRing.isLogCoord, hy] using hτ.2.1 i
    · simpa [LogRegularLocalRing.coord, LogRegularLocalRing.isLogCoord, hW] using hτ.2.2 i
  · intro i hi
    rcases i with i | i | i
    · simpa [LogRegularLocalRing.coord] using C.x_ne i
    · simp [LogRegularLocalRing.isLogCoord] at hi
    · simp [LogRegularLocalRing.isLogCoord] at hi
  · exact hkeep C.R.one_mem
  · intro i
    refine ⟨1 + X (Sum.inl i), hasCoeffsIn_one_add_X C.R _, by simp, ?_⟩
    simpa [he] using hτ.1 i

section
variable {K : Type u} [Field K] [Algebra k K] {σ τ : Type} [Finite σ]

noncomputable def compSubst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom k K σ) : PowerSeriesHom k K τ :=
  ((substAlgHom (R := K) (S := K) (hasSubst_of_constantCoeff_zero hc)).restrictScalars (⊥ : Subfield k)).comp q

lemma compSubst_apply (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom k K σ) (f : K) :
    compSubst c hc q f = subst c (q f) := by
  simp [compSubst]

lemma constantCoeff_subst_of_constantCoeff_eq_zero (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (subst c F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h2 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  rw [h1, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc h2]
  simp

lemma isConstantCoeffSection_compSubst (c : σ → MvPowerSeries τ K) (hc : ∀ i, constantCoeff (c i) = 0) (q : PowerSeriesHom k K σ) (hq : IsConstantCoeffSection q) :
    IsConstantCoeffSection (compSubst c hc q) := by
  intro f
  rw [compSubst_apply, constantCoeff_subst_of_constantCoeff_eq_zero c hc, hq f]

lemma hasCoeffsIn_subst (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R : Set K) (subst c F) := by
  have h1 : HasCoeffsIn (spanIn R ({1} : Set K)) F := fun d => (mem_spanIn_singleton_one_iff R _).2 (hF d)
  have := hA.coefIn_subst (R := R) (S := ({1} : Set K)) (c := c) (fun i => ⟨hcR i, hc i⟩) h1
  exact fun d => (mem_spanIn_singleton_one_iff R _).1 (this d)

lemma preserves_compSubst (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : PowerSeriesHom k K σ)
    (hq : Preserves q (R : Set K)) : Preserves (compSubst c hc q) (R : Set K) := by
  intro f hf
  rw [compSubst_apply]
  exact hasCoeffsIn_subst hA c hc hcR (hq f hf)

lemma isUnitMultiple_compSubst (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (q : PowerSeriesHom k K σ) {m : K}
    (hq : IsUnitMultiple (R : Set K) q m) : IsUnitMultiple (R : Set K) (compSubst c hc q) m := by
  obtain ⟨u, hu, hu1, hqm⟩ := hq
  have ha := hasSubst_of_constantCoeff_zero hc
  refine ⟨subst c u, hasCoeffsIn_subst hA c hc hcR hu, by rw [constantCoeff_subst_of_constantCoeff_eq_zero c hc, hu1], ?_⟩
  rw [compSubst_apply, hqm, subst_mul ha, subst_C]
end

lemma subst_one {K : Type u} [Field K] {σ τ : Type} [Finite σ] (c : σ → MvPowerSeries τ K)
    (hc : ∀ i, constantCoeff (c i) = 0) : subst c (1 : MvPowerSeries σ K) = 1 := by
  rw [← coe_substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc), map_one]

theorem exists_isCoordinateTranslation_of_isTranslationBall (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η)
    (q : PowerSeriesHom k K C.CoordinateIndex) (hq : IsTranslationBall k q C.coord C.isLogCoord) (hk : C.PreservesRingAndMonomials q) (l : C.CoordinateIndex) :
    ∃ α : PowerSeriesHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesRingAndMonomials α := by
  let c : C.CoordinateIndex → MvPowerSeries Unit K := fun i => if i = l then X () else 0
  have hc : ∀ i, constantCoeff (c i) = 0 := by
    intro i; by_cases h : i = l <;> simp [c, h]
  have hcR : ∀ i, HasCoeffsIn (C.R : Set K) (c i) := by
    intro i; by_cases h : i = l
    · simp only [c, h, if_true]; exact hasCoeffsIn_X C.R ()
    · simp only [c, h, if_false]; intro d; simp [C.R.zero_mem]
  refine ⟨compSubst c hc q, ⟨isConstantCoeffSection_compSubst c hc q hq.1, ?_⟩, preserves_compSubst hA c hc hcR q hk.1,
    fun i => isUnitMultiple_compSubst hA c hc hcR q (hk.2 i)⟩
  intro i
  have ha := hasSubst_of_constantCoeff_zero hc
  have h1 := subst_one c hc
  rw [compSubst_apply, hq.2.2.2.1 i]
  by_cases h : i = l
  · subst h
    rw [if_pos rfl]
    cases C.isLogCoord i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h1]
  · rw [if_neg h]
    cases C.isLogCoord i <;> simp [subst_mul ha, subst_add ha, subst_X ha, c, h, h1]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

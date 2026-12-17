import Desingularization.SemistableReduction.CubeCharts.LogCoordinateTranslations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem mapsToUnitMultiple_mono {K : Type u} [Field K] [Algebra k K] {σ : Type} {S T : Set K} {τ : K → MvPowerSeries σ K} {m : K}
    (hST : S ⊆ T) (h : MapsToUnitMultiple S τ m) : MapsToUnitMultiple T τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => hST (hu d), hu1, hτ⟩

theorem preservesChart_of_isLocalizationOf {K : Type u} [Field K] [Algebra k K] (hKeep : CoeffPreservationProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (σ : LogCoordinateSystem η) {τs : Type}
    (τ : SeriesAlgHom k K τs) (hmove : IsDeformation τ) (E : Subalgebra k K) (hloc : IsLocalizationOf E σ.R) (hkE : PreservesCoeffs τ E)
    (hsc : ∀ i, MapsToUnitMultiple (σ.R : Set K) τ (σ.x i)) : σ.PreservesChart τ :=
  ⟨hKeep.kloc τ hmove hkE hloc, hsc⟩

theorem mapsToUnitMultiple_of_div_mem {K : Type u} [Field K] [Algebra k K] (hKeep : CoeffPreservationProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (σ : LogCoordinateSystem η) {τs : Type}
    (τ : SeriesAlgHom k K τs) (hmove : IsDeformation τ) (hk : PreservesCoeffs τ σ.R) {p₀ m : K} (hp₀ : p₀ ∈ σ.R) (hp0 : p₀ ≠ 0)
    (hsc : MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) τ p₀) (hm : m ∈ σ.R) (hm0 : m ≠ 0) (hdiv : p₀ / m ∈ σ.R) :
    MapsToUnitMultiple (σ.R : Set K) τ m := by
  refine hKeep.kmono τ (πR := {p₀}) hmove σ.pt hk (by simpa using hp₀) ⟨p₀, rfl, hp0⟩ ?_ hm hm0 ?_
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    obtain ⟨u, hu, -, hτ⟩ := hsc
    intro d
    rw [hτ, coeff_C_mul]
    refine ⟨σ.R.mul_mem hp₀ ((bot_le : (⊥ : Subalgebra k K) ≤ σ.R) (hu d)), 1, ?_⟩
    rw [pow_one, mul_comm]
    exact Submodule.smul_mem _ (⟨_, (bot_le : (⊥ : Subalgebra k K) ≤ σ.R) (hu d)⟩ : σ.R)
      (Submodule.subset_span rfl)
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    refine ⟨hp₀, 1, ?_⟩
    rw [pow_one, show f = (⟨f / m, hdiv⟩ : σ.R) • m by
      show f = f / m * m; rw [div_mul_cancel₀ _ hm0]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_mul {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {β : Type} (s : Finset β) (f : β → K)
    (h : ∀ b ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f b)) : Desingularization.LogRegularModels.IsUnitIn R (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.LogRegularModels.IsUnitIn, R.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData

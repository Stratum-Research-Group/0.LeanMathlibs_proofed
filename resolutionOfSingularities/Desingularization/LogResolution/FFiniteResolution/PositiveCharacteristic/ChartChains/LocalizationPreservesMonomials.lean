import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.LogRegularLocalRingOverChart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isUnitMultiple_mono {K : Type u} [Field K] [Algebra k K] {σ : Type} {S T : Set K} {τ : K → MvPowerSeries σ K} {m : K}
    (hST : S ⊆ T) (h : IsUnitMultiple S τ m) : IsUnitMultiple T τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => hST (hu d), hu1, hτ⟩

theorem preservesRingAndMonomials_of_isLocalizationOf {K : Type u} [Field K] [Algebra k K] (hKeep : PreservationProperties k) {η : SeminormPoint k K} (σ : LogRegularLocalRing η) {τs : Type}
    (τ : PowerSeriesHom k K τs) (hmove : IsConstantCoeffSection τ) (E : Subalgebra k K) (hloc : IsLocalizationOf E σ.R) (hkE : Preserves τ E)
    (hsc : ∀ i, IsUnitMultiple (σ.R : Set K) τ (σ.x i)) : σ.PreservesRingAndMonomials τ :=
  ⟨hKeep.kloc τ hmove hkE hloc, hsc⟩

theorem isUnitMultiple_of_dvd_of_isUnitMultiple {K : Type u} [Field K] [Algebra k K] (hKeep : PreservationProperties k) {η : SeminormPoint k K} (σ : LogRegularLocalRing η) {τs : Type}
    (τ : PowerSeriesHom k K τs) (hmove : IsConstantCoeffSection τ) (hk : Preserves τ σ.R) {p₀ m : K} (hp₀ : p₀ ∈ σ.R) (hp0 : p₀ ≠ 0)
    (hsc : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ p₀) (hm : m ∈ σ.R) (hm0 : m ≠ 0) (hdiv : p₀ / m ∈ σ.R) :
    IsUnitMultiple (σ.R : Set K) τ m := by
  refine hKeep.kmono τ (πR := {p₀}) hmove σ.pt hk (by simpa using hp₀) ⟨p₀, rfl, hp0⟩ ?_ hm hm0 ?_
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    obtain ⟨u, hu, -, hτ⟩ := hsc
    intro d
    rw [hτ, coeff_C_mul]
    refine ⟨σ.R.mul_mem hp₀ (GlobalPresentations.mem_of_mem_primeSubfield_bot σ.R (hu d)), 1, ?_⟩
    rw [pow_one, mul_comm]
    exact Submodule.smul_mem _ (⟨_, GlobalPresentations.mem_of_mem_primeSubfield_bot σ.R (hu d)⟩ : σ.R)
      (Submodule.subset_span rfl)
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨hp₀, 1, ?_⟩
    rw [pow_one, show f = (⟨f / m, hdiv⟩ : σ.R) • m by
      show f = f / m * m
      rw [div_mul_cancel₀ _ hm0]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_mul {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {β : Type} (s : Finset β) (f : β → K)
    (h : ∀ b ∈ s, IsUnitIn R (f b)) : IsUnitIn R (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsUnitIn, R.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

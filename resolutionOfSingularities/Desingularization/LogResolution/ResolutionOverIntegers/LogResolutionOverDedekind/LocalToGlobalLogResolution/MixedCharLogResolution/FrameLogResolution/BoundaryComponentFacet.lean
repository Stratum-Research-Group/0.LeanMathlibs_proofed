import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem isUnitIn_unitMonomial_div_pow_ord (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {π' : IdealSheaf k K} {ξ : Subalgebra k K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π' ξ) = radicalIn ξ {unitMonomial e β}) {g : K} (hg : LocalToricChart.IsMonomialGenerator π' ξ g) (a : Fin r → ℤ) :
    IsUnitIn ξ (unitMonomial e a / g ^ (ord π' ξ (unitMonomial e a))) := by
  have hπξ : π' ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hQ : ∀ c ∈ Q, IsUnitIn ξ (unitMonomial e c / g ^ (ord π' ξ (unitMonomial e c))) := by
    intro c hc
    obtain ⟨n, hn, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_boundaryMonoid T hξA hradξ hπξ hc)
    rw [hord, zpow_natCast]
    exact hn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_eq_sub_of_closure_eq_top T.toric.2.2 a
  have h := LocalToricChart.isUnitIn_div (hQ c₁ hc₁) (hQ c₂ hc₂)
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have heq : unitMonomial e c₁ / g ^ (ord π' ξ (unitMonomial e c₁)) / (unitMonomial e c₂ / g ^ (ord π' ξ (unitMonomial e c₂))) =
      unitMonomial e (c₁ - c₂) / g ^ (ord π' ξ (unitMonomial e c₁) - ord π' ξ (unitMonomial e c₂)) := by
    rw [unitMonomial_sub, zpow_sub₀ hg0]
    have := unitMonomial_ne_zero e c₂
    field_simp
  rw [heq] at h
  rwa [LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg h]

theorem exists_isFacetFunctional_ord_of_isBoundaryComponent (hM : ChartMonomialExpansionProperties k) (hp : p.Prime) (hnu : ¬ IsUnit (p : k))
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {π' : IdealSheaf k K} {R ξ : Subalgebra k K} (hξA : ξ ∈ spec A)
    (hαξ : unitMonomial e α ∈ nonUnitsIn ξ) (hradξ : radicalIn ξ (π' ξ) = radicalIn ξ {unitMonomial e β}) (hRξ : R ≤ ξ) (hc : IsBoundaryComponent π' ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧
      (∀ a, ord π' ξ (unitMonomial e a) = φ a) ∧ φ α ≠ 0 := by
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hc
  have hπξ : π' ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have hU := isUnitIn_unitMonomial_div_pow_ord T hξA hradξ hg
  have h0 : ∀ a, IsUnitIn ξ (unitMonomial e a) → ord π' ξ (unitMonomial e a) = 0 := fun a ha =>
    LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact ha)
  have hadd : ∀ a b, ord π' ξ (unitMonomial e (a + b)) = ord π' ξ (unitMonomial e a) + ord π' ξ (unitMonomial e b) := by
    intro a b
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have h := LocalToricChart.isUnitIn_mul (hU a) (hU b)
    rwa [show unitMonomial e a / g ^ ord π' ξ (unitMonomial e a) * (unitMonomial e b / g ^ ord π' ξ (unitMonomial e b)) =
      unitMonomial e (a + b) / g ^ (ord π' ξ (unitMonomial e a) + ord π' ξ (unitMonomial e b)) by
        rw [unitMonomial_add, zpow_add₀ hg0]; field_simp] at h
  refine ⟨AddMonoidHom.mk' (fun a => ord π' ξ (unitMonomial e a)) hadd, ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩,
    fun a _ hu => h0 a (LocalToricChart.isUnitIn_mono hRξ hu), fun a => rfl, ?_⟩
  · obtain ⟨n, -, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_boundaryMonoid T hξA hradξ hπξ ha)
    show 0 ≤ ord π' ξ (unitMonomial e a)
    rw [hord]
    exact Int.natCast_nonneg n
  · obtain ⟨q, hq, u, hu, hgu⟩ := exists_eq_unit_mul_unitMonomial hM hp hnu T hξA hαξ hradξ hg.1
    refine ⟨q, hq, ?_⟩
    show ord π' ξ (unitMonomial e q) = 1
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have hq' : unitMonomial e q / g ^ (1 : ℤ) = u⁻¹ := by
      rw [zpow_one, hgu]
      have := hu.2.1
      have := unitMonomial_ne_zero e q
      field_simp
    rw [hq']
    exact LocalToricChart.isUnitIn_inv hu
  · change ord π' ξ (unitMonomial e b) = 0 at hb
    have hub : IsUnitIn ξ (unitMonomial e b) := by
      have := hU b
      rwa [hb, zpow_zero, div_one] at this
    obtain ⟨d, hd, b', hb', hud, hub', rfl⟩ := exists_sub_eq_of_isUnitIn_unitMonomial hM hp hnu T hξA hαξ hub
    exact ⟨d, hd, b', hb', h0 d hud, h0 b' hub', rfl⟩
  · show ord π' ξ (unitMonomial e α) ≠ 0
    intro h
    have hα := hU α
    rw [h, zpow_zero, div_one] at hα
    exact hαξ.2 hα

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

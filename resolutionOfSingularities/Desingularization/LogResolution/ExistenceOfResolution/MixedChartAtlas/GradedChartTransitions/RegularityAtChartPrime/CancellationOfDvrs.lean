import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.DvrDomination
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.RegularLocalRingAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.CancellationOfDvrs
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.mul_eq_mul_of_inv_div_mul_eq {F : Type*} [Field F] (a b y x : F) (ha : a ≠ 0) (h : (a / b)⁻¹ * y = x) : a * x = b * y := by
  rw [← h, inv_div, ← mul_assoc, mul_div_cancel₀ _ ha]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.mul_eq_mul_of_mul_eq_of_inv_mul_eq {F : Type*} [Field F] (f x₁ y₁ x₂ y₂ : F) (hf : f ≠ 0) (e₁ : f * y₁ = x₁) (e₂ : f⁻¹ * y₂ = x₂) :
    x₁ * x₂ = y₁ * y₂ := by
  rw [← e₁, ← e₂, mul_mul_mul_comm, mul_inv_cancel₀ hf, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_mul_not_mem_of_forall_dvr {O₀ : Type u} [CommRing O₀] [IsDomain O₀] (P : Ideal O₀) [hP : P.IsPrime]
    [IsNoetherianRing (Localization.AtPrime P)] [IsIntegrallyClosed (Localization.AtPrime P)]
    (a : FractionRing O₀) (b : O₀) (ha : a ≠ 0) (hb : algebraMap O₀ (FractionRing O₀) b ≠ 0)
    (hW : ∀ W : ValuationSubring (FractionRing O₀), IsDiscreteValuationRing W →
      (∀ x y : O₀, y ∉ P → algebraMap O₀ (FractionRing O₀) x / algebraMap O₀ (FractionRing O₀) y ∈ W) →
      (∀ x ∈ P, W.valuation (algebraMap O₀ (FractionRing O₀) x) < 1) →
      a / algebraMap O₀ (FractionRing O₀) b ∈ W ∧ (a / algebraMap O₀ (FractionRing O₀) b)⁻¹ ∈ W) :
    ∃ x y : O₀, y ∉ P ∧ x ∉ P ∧
      a * algebraMap O₀ (FractionRing O₀) y = algebraMap O₀ (FractionRing O₀) b * algebraMap O₀ (FractionRing O₀) x := by
  obtain ⟨x₁, y₁, hy₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime P _ (fun W hW' h1 h2 => (hW W hW' h1 h2).1)
  obtain ⟨x₂, y₂, hy₂, e₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime P _ (fun W hW' h1 h2 => (hW W hW' h1 h2).2)
  refine ⟨y₂, x₂, fun hx => ?_, hy₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.mul_eq_mul_of_inv_div_mul_eq _ _ _ _ ha e₂⟩
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.mul_eq_mul_of_mul_eq_of_inv_mul_eq _ _ _ _ _ (div_ne_zero ha hb) e₁ e₂
  rw [← map_mul, ← map_mul] at h3
  have h12 := IsFractionRing.injective O₀ (FractionRing O₀) h3
  have hin : y₁ * y₂ ∈ P := h12 ▸ P.mul_mem_left x₁ hx
  rcases hP.mem_or_mem hin with h | h
  · exact hy₁ h
  · exact hy₂ h

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.CancellationOfDvrs

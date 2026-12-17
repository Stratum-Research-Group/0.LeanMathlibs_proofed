import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem exists_pMonomial_expansion_of_pSpansWithin_centerLocalizationSet {p : ℕ} {κ F : Type u} [Field κ] [Field F] [Algebra κ F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Valuation F ℝ≥0) {r : ℕ} (x : Fin r → F) (τ : ι → F) {S A₂ : Subalgebra κ F} (h : A₂ ≤ S)
    (hτ : PSpansWithin p (centerLocalizationSet v (A₂ : Set F)) τ) : ∀ a ∈ A₂, ∃ c : (ι → Fin p) → F, a = ∑ I, pMonomial p τ I * c I ^ p ∧
      ∀ I, ∃ b ∈ A₂, IsUnitTimesMonomial v S x b ∧ c I * b ∈ A₂ := fun a ha => by
  obtain ⟨c, hc, e⟩ := hτ a (le_centerLocalization (v := v) A₂ ha)
  refine ⟨c, e, fun I => ?_⟩
  obtain ⟨g, hg, b, hb, hb1, e'⟩ := hc I
  exact ⟨b, hb, isUnitTimesMonomial_of_valuation_eq_one (h hb) hb1, by rw [e', div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one hb1)]; exact hg⟩

end Desingularization.LogResolution.ThickLocalUniformization

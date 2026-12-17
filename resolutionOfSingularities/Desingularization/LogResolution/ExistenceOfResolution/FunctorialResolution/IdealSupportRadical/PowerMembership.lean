import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.ChartLocalizationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PrincipalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSupportRadical.PowerMembership
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSupportRadical.pow_mem_of_support_subset {B : Scheme.{u}} (π JJ : B.IdealSheafData) (hs : (JJ.support : Set B) ⊆ π.support)
    (U : B.affineOpens) (a : Γ(B, U.1)) (ha : a ∈ π.ideal U) : ∃ k : ℕ, a ^ k ∈ JJ.ideal U := by
  have h1 : π.radical ≤ JJ.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono hs
  have h2 : a ∈ (JJ.ideal U).radical := by
    have := h1 U (Scheme.IdealSheafData.le_radical π U ha)
    rwa [Scheme.IdealSheafData.radical_ideal] at this
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSupportRadical.PowerMembership

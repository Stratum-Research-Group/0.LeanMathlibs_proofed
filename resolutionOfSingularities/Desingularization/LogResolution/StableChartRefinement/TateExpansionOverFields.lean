import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace IsPresentedFunction
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

end IsPresentedFunction
open Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem presentedFunctionTateExpansion_of_forall_field (hT : ∀ (κ : Type u) [Field κ], HenselianFunctions.HasRestrictedPowerSeriesExpansion κ) : PresentedFunctionTateExpansion.{u} := by
  intro A _ g I F _ _ _ e f b₀ hf
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    obtain ⟨c, h1, h2⟩ := hT g A I F e f b₀ (overField_of_ground_le_range g (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩) hf)
    exact ⟨c, fun d => (iff_overGroundField_of_isGround h).2 (h1 d), h2⟩
  · obtain ⟨c, h1, h2⟩ := henselianFunctionIsRestrictedPowerSeries A I F e f b₀
      ((iff_isHenselianFunctionWithResidue_of_not_isGround fun h' => h ((isGround_map_iff _ (C_injective _ _)).1 h')).1 hf)
    exact ⟨c, fun d => of_isHenselianFunctionWithResidue (h1 d), h2⟩

end Desingularization.LogResolution.PushedBall

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.PolytopeMonoidFreeLattice
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.SplitWithFreeConstants
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

theorem torificMonoidFiniteAndSplitWithConstants_of_generated {k : Type u} [Field k] [IsAlgClosed k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (hM2 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationOfGeneratorsIsPolytopeMonoid.{u}) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants vk := by
  intro r c M m t wt q m₁ hm hM hq hm₁ hm₁b hw₁
  obtain ⟨S₀, hS, hgen⟩ := hM1 k vk r m t hm
  have hw0 : wt (0, 0, 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact hMne hq.symm
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_finset_generating_weight_zero S₀ wt hS hgen hw0, fun l => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_finite_set_weight_representatives S₀ wt hS hgen hw0 l, fun g hg hnc => ?_⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_isSplitWithFreeConstants_torificChartMonoid hM (fun l => (hg l).1) (fun l => (hg l).2) hq
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_polytopeMonoid_eq_torificChartMonoid_freeLattice hM1 hM2 hm hM (fun l => (hg l).1) (fun l => (hg l).2) hq hm₁ hm₁b hw₁ hnc)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies

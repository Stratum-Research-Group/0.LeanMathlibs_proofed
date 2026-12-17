import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralClosureIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CentersOnCubesAndBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def GaussPointsOfCubes.GaussPointIsGaussExtension : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ z ∈ B.F.tube B.variety, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ →
    IsGaussExtension i v (fun a => z.v (v a)) η ζ

theorem gaussPointsOfCubes_of_gaussPointIsGaussExtension (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.CubeFamilyProperties vk) (hFc : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk)
    (hGE : GaussExtensionProperties vk) (hW : BallFamilies.CubeWordsExtend vk) (hH : StableIdealHomogeneousComponents vk) (h1 : GaussPointsOfCubes.GaussPointIsGaussExtension vk) : GaussPointsOfCubes vk := by
  intro A B i ι _ v N hc
  refine ⟨h1 A B i ι v N hc, fun η ζ c hη hcb hG => ?_⟩
  have hζt := (GaussPointsOfCubes.mem_tube_and_hasCenter_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG).1
  exact ⟨hζt, fun hisG => GaussPointsOfCubes.isGaussPoint_of_isGaussExtension hL hFc hWeightedBoundProperties hGE hW A B i ι v N hc η ζ c hη hcb hG hisG,
    fun s hs hSA => GaussPointsOfCubes.isInvariantUnderUnitBalls_pullbackIdeal hL hF hC hH A B i ι v N hc s hs η ζ hζt hG.1 hSA⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

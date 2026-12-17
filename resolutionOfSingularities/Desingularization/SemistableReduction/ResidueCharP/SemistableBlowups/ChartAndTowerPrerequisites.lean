import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ChartLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusSplittingByWeights
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeTowerExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableSncRefinement
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem cubeTowerInputs_of_algebraFamilyMonoidHypotheses {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeTowerInputs g.vE :=
  Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE hE

theorem hasCodimDimAddRank_and_abhyankarInequality {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingForFamiliesOfCodim g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeModelOfBallRadiusOfCodim g.vE :=
  have E := cubeTowerInputs_of_algebraFamilyMonoidHypotheses g hE
  ⟨E.codDim, E.abhyankarInequalityForAllFrames, E.patchingAlongSliceForAllFrames, E.patchingForFamiliesOfCodim_of_existsWallBlowupCodimLE E.existsWallBlowupCodimLE, E.existsCubeModelOfBallRadiusOfCodim⟩

theorem extensionPropertyOfDimLe_of_localCubeRefinement {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE) (st : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE) (n : ℕ) (hC : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n)
    (hL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExtensionPropertyOfDimLe g.vE n :=
  Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.extensionPropertyOfDimLe_of_cubeTowerInputs (cubeTowerInputs_of_algebraFamilyMonoidHypotheses g hE) (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.existsNearbyBoundingIdealOfRankOfCodim_of_forAllFrames g.vE st) n hC hL

end Desingularization.SemistableReduction.LevelIdeals

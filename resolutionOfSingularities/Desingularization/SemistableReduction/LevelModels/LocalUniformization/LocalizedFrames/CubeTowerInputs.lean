import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
structure CubeTowerInputs {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : Prop where
  algebraicLemmas : AlgebraicLemmas vk
  familyProperties : FamilyLemmas vk
  cubeEx : ExistsCube vk
  cube_properties : CubeProperties vk
  cubeGood : CubeHasLogCoordinates vk
  torify : WallTorification vk
  quot : WallQuotient vk
  cod0 : StableIdealsRelatedOfCodimZero vk
  ballEx : ExistsAppendBallFamily vk
  ballCod : CodimLEOfBallFamily vk
  ballDn : DiffNormLeOfBallFamily vk
  diffExt : BallFamilies.ExistsDiffIdealOfStrictlyStable vk
  liftCod : BallFamilies.CodimBoundOfLift vk
  qPull : BallFamilies.CubePullbackIdeals vk
  cube_blowup_liesOver_blowup : BallFamilies.CubeBlowupLiesOverBlowup vk
  codDim : HasCodimDimAddRank vk
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

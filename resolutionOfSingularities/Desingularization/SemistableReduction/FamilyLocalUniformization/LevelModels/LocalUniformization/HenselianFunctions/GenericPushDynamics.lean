import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.DynamicsOfGenericPush
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PushMapsUnitBall
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.GenericParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageRingRegularAtCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RegularAtCenterOfStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RationalRankImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationImageChart
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace DynamicsExistence
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem genericPushPropertiesOfHyps : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericPushPropertiesOfHyps (X := X) (Y := Y) := by
  intro Z hB hC hA hAk _ hGaussAdjoin hGQ hg
  have := hC
  have := hA
  have := hAk
  refine ⟨?_, ?_, ?_⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.existsCommonGenericParam_of_isLargeExtension hB Z
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.pushMapsUnitBallInto_of_exists_isometry hB Z hGaussAdjoin hGQ hg
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.pushMapsUnitBallOnto_of_exists_isometry hB Z hGaussAdjoin hGQ hg

theorem existsDynamics : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsDynamics (X := X) (Y := Y) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.existsDynamics_of_genericPushProperties Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.extensionsCompatible Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.gaussTuplesOfGaussBase Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsExistence.genericPushPropertiesOfHyps

theorem imageRingIsRegularAtCenter_of_residueTrdegAttained (hRes : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ImageRingIsRegularAtCenter (X := X) (Y := Y) := by
  intro Z j hj hH
  have h := hH
  obtain ⟨hB, -, hA, hAk, -⟩ := h
  have := hA
  have := hAk
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.imageRingIsRegularAtCenter_of_residueTrdegAttained (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.regularAtCenterOfStandardEtale hB.ground) hRes Z j hj hH

theorem existsChartAtCenterOfImage_of_residueTrdegAttained (hRes : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)) (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.existsChartAtCenterOfImage_of_isRegular_of_memHenselization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsExistence.imageRingIsRegularAtCenter_of_residueTrdegAttained hRes) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.MemHenselizationPushedChart.memHenselizationImageChart_of_inverseAfterExtensionEq hTowerInverse)

end DynamicsExistence
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

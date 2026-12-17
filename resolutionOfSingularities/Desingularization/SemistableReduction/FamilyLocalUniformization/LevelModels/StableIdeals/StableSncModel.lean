import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
import Desingularization.SemistableReduction.SncBlowups.StarredIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.WeightedBlowupIdeal
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.TaylorNormBounds
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings
universe u

theorem fieldExtensionProperty (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk :=
  fun n => Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.ResolutionTheorems.localRefinementUpToDim Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients kk p n

theorem existsStableSncModel (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsStableSncModel kk p 0 (Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0)

theorem oneIdealStableAndPrincipal (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.OneIdealStableAndPrincipal kk := by
  intro T
  have hStab := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties kk p 0 (Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0)
  refine ⟨?_, fun R _ => ⟨1, (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.spanIn_one R).symm⟩⟩
  exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isStable_oneIdeal (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) hStab T

theorem existsResidueFieldOfFramePoint (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Desingularization.SemistableReduction.LevelSubrings.ExistsResidueFieldOfFramePoint kk := by
  intro B ξ hξ
  obtain ⟨chart, -, hξA0, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt B.F.var hξ
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).spec_iff.1 hξA0).1
  exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.exists_isResidueMap (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) ξ hloc

theorem oneIdealStableModelEq (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.OneIdealStableModelEq kk := by
  intro B
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hStab := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE
  have hNormBlowupIsVariety := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety kk p 0 hE
  exact ⟨Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ExistsStableBlowupSncAlongClosure.isStable_oneIdeal (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) hStab B,
    Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm.normalizedBlowup_one B.F hNormBlowupIsVariety⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

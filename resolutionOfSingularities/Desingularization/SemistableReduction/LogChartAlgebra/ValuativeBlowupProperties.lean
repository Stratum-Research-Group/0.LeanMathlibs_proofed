import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationInvariant
import Desingularization.SemistableReduction.LogChartAlgebra.CoherentIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosure
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureInvariance
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeCriterion
import Desingularization.SemistableReduction.LogChartAlgebra.KrullDomain
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartDescription
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.ClosureExtension
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupComposition
import Desingularization.SemistableReduction.LogChartAlgebra.SeminormPoints
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupModels
import Desingularization.SemistableReduction.LogChartAlgebra.IdealNormEquality
import Desingularization.SemistableReduction.LogChartAlgebra.TubePointSeparation
import Desingularization.SemistableReduction.LogChartAlgebra.CompactCenteredOnChart
import Desingularization.SemistableReduction.LogChartAlgebra.TubeTopology
import Desingularization.SemistableReduction.LogChartAlgebra.GradingTranscendenceDegree
import Desingularization.SemistableReduction.LogChartAlgebra.BlowupCompositionStability
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.SeriesFamilies.Properties
import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservation
namespace Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
theorem subalgebraSpectrumProperties : SubalgebraSpectrumProperties k := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
theorem gradingProperties : GradingProperties k := gradingProperties_of_subalgebraSpectrumProperties k (subalgebraSpectrumProperties k)
theorem normalVarietyProperties : NormalVarietyProperties k := normalVarietyProperties_of_gradingProperties k (subalgebraSpectrumProperties k) (gradingProperties k)
theorem normalizationFinite : NormalizationFinite k := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k
theorem idealSheafAxioms : CoherentIdealProperties k := coherentIdealProperties_of_normalVarietyProperties (subalgebraSpectrumProperties k) (gradingProperties k) (normalVarietyProperties k)
theorem integralClosureAxioms : IntegralClosureProperties k := integralClosureProperties_of_subalgebraSpectrumProperties k (subalgebraSpectrumProperties k)
theorem valuativeCriterion : ValuativeCriterion k := Desingularization.SemistableReduction.BirationalAlgebra.valuativeCriterion k (subalgebraSpectrumProperties k) (integralClosureAxioms k)
theorem krullProperty : KrullProperty k := krullProperty_of_subalgebraSpectrumProperties k (subalgebraSpectrumProperties k)
theorem coeffPreservationProperties : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k :=
  Desingularization.SemistableReduction.BallFamilies.coeffPreservationProperties k (subalgebraSpectrumProperties k) (krullProperty k) (integralClosureAxioms k) (normalizationFinite k) (Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.coeffSpanProperties k) (Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.deformationExtensionProperties k)
theorem normalizationInvariant : NormalizationInvariant k := Desingularization.SemistableReduction.BirationalAlgebra.normalizationInvariant k (normalizationFinite k) (coeffPreservationProperties k)
theorem normalizedBlowupChartDescription : NormalizedBlowupChartDescription k := normalizedBlowupChartDescription_of_normalizationFinite k (subalgebraSpectrumProperties k) (gradingProperties k) (idealSheafAxioms k) (normalizationFinite k) (normalizationInvariant k)
theorem integralClosureInvariant : IntegralClosureInvariant k := integralClosureInvariant_of_normalizedBlowupChartDescription k (subalgebraSpectrumProperties k) (gradingProperties k) (idealSheafAxioms k) (normalizedBlowupChartDescription k)
theorem valuationPointAxioms : SeminormPointProperties k := seminormPointProperties_of_integralClosureProperties k (integralClosureAxioms k)
theorem normalizedBlowupProperties : NormalizedBlowupProperties k := normalizedBlowupProperties_of_seminormPointProperties k (subalgebraSpectrumProperties k) (normalVarietyProperties k) (idealSheafAxioms k) (integralClosureAxioms k) (normalizedBlowupChartDescription k) (valuationPointAxioms k)
theorem closureExtensionProperties : ClosureExtensionProperties k := closureExtensionProperties_of_gradingProperties k (subalgebraSpectrumProperties k) (gradingProperties k) (normalVarietyProperties k)
theorem normalizedBlowupComp : NormalizedBlowupComp k :=
  Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupComp k (subalgebraSpectrumProperties k) (normalVarietyProperties k) (idealSheafAxioms k) (integralClosureAxioms k) (normalizedBlowupChartDescription k) (normalizedBlowupProperties k) (closureExtensionProperties k)
theorem normalizedBlowupModelProperties : NormalizedBlowupModelProperties k :=
  normalizedBlowupModelProperties_of_normalizedBlowupComp k (subalgebraSpectrumProperties k) (normalVarietyProperties k) (idealSheafAxioms k) (integralClosureAxioms k) (integralClosureInvariant k) (valuativeCriterion k) (normalizedBlowupChartDescription k) (normalizedBlowupProperties k)
    (valuationPointAxioms k) (closureExtensionProperties k) (normalizedBlowupComp k)
theorem tubePointsSeparatedByIdealNorms : TubePointsSeparatedByIdealNorms k := Desingularization.SemistableReduction.BirationalAlgebra.tubePointsSeparatedByIdealNorms k (normalVarietyProperties k) (idealSheafAxioms k) (valuationPointAxioms k) (closureExtensionProperties k) (normalizedBlowupModelProperties k)
theorem tubeTopology : TubeTopology k := tubeTopology_of_tubePointsSeparated k (normalVarietyProperties k) (idealSheafAxioms k) (valuationPointAxioms k) (normalizedBlowupModelProperties k) (tubePointsSeparatedByIdealNorms k)
theorem normalizedBlowupIsVariety : NormalizedBlowupIsVariety k := (normalizedBlowupProperties k).isVariety
theorem integralClosureEqOfNormEq : IntegralClosureEqOfNormEq k :=
  Desingularization.SemistableReduction.BirationalAlgebra.integralClosureEqOfNormEq k (subalgebraSpectrumProperties k) (normalVarietyProperties k) (idealSheafAxioms k) (integralClosureAxioms k) (valuativeCriterion k) (normalizedBlowupChartDescription k) (normalizedBlowupProperties k) (valuationPointAxioms k)
theorem blowupComposition : BlowupComposition k := (normalizedBlowupModelProperties k).blowupOfBlowup
theorem trdegResidueEqEffPlusRank : TrdegResidueEqEffPlusRank k := trdegResidue_eq_eff_add_rank k
end Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties

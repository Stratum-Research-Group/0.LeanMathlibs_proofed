import Desingularization.LogResolution.NormalizedBlowupResolution.NormalizedBlowupResolution
import Desingularization.LogResolution.NormalizedBlowupResolution.IntegralClosurePowerPullback
import Desingularization.LocalUniformization.PerfectBaseField
import Mathlib
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.FunctionFieldModels.StalkImageSpecialization
import Desingularization.LogResolution.FunctionFieldModels.ProjectiveModels
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.LogChartAlgebra.GradedCharts
import Desingularization.LogResolution.LogChartAlgebra.NormalVarieties
import Desingularization.LogResolution.LogChartAlgebra.FiniteNormalization
import Desingularization.LogResolution.LogChartAlgebra.TorusTwist
import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.TorusFamilies.CharacterCoefficients
import Desingularization.LogResolution.LocalPrincipalization.MonomialSubmodules
import Desingularization.LogResolution.LogChartAlgebra.ChartGrading
import Desingularization.LogResolution.LogChartAlgebra.IntegralClosureIdeal
import Desingularization.LogResolution.LogChartAlgebra.RealValuations
import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowupCharts
import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowups
import Desingularization.LogResolution.LogChartAlgebra.PointCenters
import Desingularization.LogResolution.LocalPrincipalization.CentersOnNormalizedBlowup
import Desingularization.LogResolution.LogChartAlgebra.BoundedValuations
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.PresentationChains.LogBlowupProperties
import Desingularization.LogResolution.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.TorusFamilies.SeminormLocalization
import Desingularization.LogResolution.TorusFamilies.SumExponentSplit
import Desingularization.LogResolution.TorusFamilies.RestrictCoeffs
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
import Desingularization.LogResolution.LocalizedFrames.PatchingAndCharts
import Desingularization.LocalUniformization.ResolutionAndUniformization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SingleBlowupResolution
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.SchemeModels Desingularization.RegularLocalRings
universe u

namespace IdealBoundCharts
open Desingularization.LogResolution.SingleBlowupResolution.NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

structure ChartWithIdealBound (J : Desingularization.LogRegularModels.IdealSheaf k K) (I₀ e : X₀.IdealSheafData) extends AffineChart M₀ J I₀ where
  ecd : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (SectionsInFunctionField.sectionsImage M₀ U hη) c ^ s : Submodule (SectionsInFunctionField.sectionsImage M₀ U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogRegularModels.normalization (SectionsInFunctionField.sectionsImage M₀ U hη),
      x * h ∈ SectionsInFunctionField.sectionsToField M₀ (U : X₀.Opens) hη '' (e.ideal U : Set Γ(X₀, (U : X₀.Opens)))

end IdealBoundCharts

end Desingularization.LogResolution.SingleBlowupResolution

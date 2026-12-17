import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FormalFlows
import Desingularization.SemistableReduction.PolydiscInvariance.RegularLocalCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsTranslationDatumOfCoordinateTranslation : Prop := ∀ [Desingularization.PerfectBaseField k], LargeField k Ω → ∀ (K : IntermediateField k Ω) (Ax : Desingularization.SemistableReduction.CubeTranslations.CoordinateTranslation K),
  ∃ A : FormalFlow K, (A.cap : ℝ) = Ax.cap ∧ A.τ = Ax.τ

end Desingularization.SemistableReduction.FormalFlows

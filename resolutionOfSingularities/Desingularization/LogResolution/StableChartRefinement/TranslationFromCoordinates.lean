import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.StableTranslationCharts.CoordinateTranslations
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsTranslationOfCoordinateTranslation : Prop := ∀ [Desingularization.LogResolution.IsPerfectPrimeField k], IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω) (Ax : Desingularization.LogResolution.StableCharts.CoordinateTranslation K),
  ∃ A : FormalFlow K, (A.cap : ℝ) = Ax.cap ∧ A.τ = Ax.τ ∧ ∀ κ, Ax.σ.IsEssentiallyOfFiniteTypeOver κ → A.IsAffineOver κ

end Desingularization.LogResolution.PushedBall

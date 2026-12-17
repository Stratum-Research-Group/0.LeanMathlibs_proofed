import Desingularization.SemistableReduction.PolydiscInvariance.TorusPresentation
import Desingularization.SemistableReduction.PolydiscInvariance.ChartExtensionProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable abbrev toRatFunc (k K : Type u) [Field k] [Field K] [Algebra k K] : K →ₐ[k] RatFunc K :=
  IsScalarTower.toAlgHom k K (RatFunc K)

theorem isPureTranscendentalExtension_toRatFunc : IsPureTranscendentalExtension (toRatFunc k K) ![(RatFunc.X : RatFunc K)] := PureTranscendentalExtension.isPureTranscendentalExtension_ratFuncX

theorem fg_adjoin_image_union_singleton {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {A : Subalgebra k K} (hA : A.FG)
    (x : K') : (Algebra.adjoin k (i '' (A : Set K) ∪ {x})).FG := by
  rw [Algebra.adjoin_union, ← Subalgebra.coe_map, Algebra.adjoin_eq]
  exact (hA.map i).sup ⟨{x}, by simp⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall

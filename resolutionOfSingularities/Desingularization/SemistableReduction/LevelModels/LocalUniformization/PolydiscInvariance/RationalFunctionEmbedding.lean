import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ValuationCentersAndLocalizations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable abbrev toRatFunc (k K : Type u) [Field k] [Field K] [Algebra k K] : K →ₐ[k] RatFunc K :=
  IsScalarTower.toAlgHom k K (RatFunc K)

theorem isPurelyTranscendentalBy_toRatFunc_X : IsPurelyTranscendentalBy (toRatFunc k K) ![(RatFunc.X : RatFunc K)] := RationalFunctionExtension.isPurelyTranscendentalBy_ratFuncX

theorem fg_adjoin_image_insert {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {A : Subalgebra vk.integer K} (hA : A.FG)
    (x : K') : (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {x})).FG := by
  have h0 : (i '' (A : Set K)) = ((A.map (i.restrictScalars vk.integer) : Subalgebra vk.integer K') : Set K') := by
    rw [Subalgebra.coe_map]
    rfl
  rw [Algebra.adjoin_union, h0, Algebra.adjoin_eq]
  exact (hA.map (i.restrictScalars vk.integer)).sup ⟨{x}, by simp⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant

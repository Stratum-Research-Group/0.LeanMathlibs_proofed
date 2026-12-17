import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TaylorImageField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedTaylorMapAndExchange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ) {τ : Type} (c : σ → MvPowerSeries τ A.Ω) (hc : HasSubst c)
include hWeightedBoundProperties hR

noncomputable def substCompToPowerSeries : BoundedFractionField hWeightedBoundProperties η hR σ →ₐ[k] MvPowerSeries τ A.Ω :=
  ((substAlgHom hc).restrictScalars k).comp (toPowerSeriesAlgHom hWeightedBoundProperties η hR A)

theorem substCompToPowerSeries_apply (x : BoundedFractionField hWeightedBoundProperties η hR σ) : substCompToPowerSeries hWeightedBoundProperties η hR A c hc x = subst c (taylorMap hWeightedBoundProperties η hR A x) := by
  simp [substCompToPowerSeries, substAlgHom_apply]
  rfl

theorem substCompToPowerSeries_C (f : K) : substCompToPowerSeries hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (constRingHom (σ := σ) hWeightedBoundProperties η hR f)) =
    C (baseEmbedding hWeightedBoundProperties η hR A f) := by
  rw [substCompToPowerSeries_apply, taylorMap_C, subst_C]

theorem substCompToPowerSeries_X (i : σ) : substCompToPowerSeries hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩) =
    C (variableImage hWeightedBoundProperties η hR A i) + c i := by
  rw [substCompToPowerSeries_apply, taylorMap_X, subst_add hc, subst_C, subst_X hc]

theorem constantCoeff_substCompToPowerSeries (h0 : ∀ i, constantCoeff (c i) = 0) (x : BoundedFractionField hWeightedBoundProperties η hR σ) :
    constantCoeff (substCompToPowerSeries hWeightedBoundProperties η hR A c hc x) = A.ι x := by
  rw [substCompToPowerSeries_apply, constantCoeff_subst_of_constantCoeff_eq_zero hc h0, constantCoeff_taylorMap]

theorem isBoundedOnPolydisc_substCompToPowerSeries [Finite τ] {r : ℝ} (hr : 0 ≤ r) (h0 : ∀ i, constantCoeff (c i) = 0)
    (hb : ∀ i, IsBoundedOnPolydisc A.w (fun _ => r) (c i) 1) (F : boundedSeries hWeightedBoundProperties η hR σ) :
    IsBoundedOnPolydisc A.w (fun _ => r) (substCompToPowerSeries hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) F))
      (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K)) := by
  rw [substCompToPowerSeries_apply, taylorMap_algebraMap]
  exact hWeightedBoundProperties.subst (fun _ => zero_le_one) (fun _ => hr) (isBoundedOnPolydisc_taylorRingHomBounded hWeightedBoundProperties η hR A F) (fun i => ⟨h0 i, hb i⟩)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc

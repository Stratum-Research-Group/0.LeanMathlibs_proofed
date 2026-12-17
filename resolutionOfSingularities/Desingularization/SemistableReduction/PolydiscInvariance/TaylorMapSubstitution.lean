import Desingularization.SemistableReduction.PolydiscInvariance.TaylorMapFractionField
import Desingularization.SemistableReduction.PolydiscInvariance.TaylorMapExtensionAndExchange
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ) {τ : Type} (c : σ → MvPowerSeries τ A.Ω) (hc : HasSubst c)
include hWeightedBoundProperties hR

noncomputable def taylorMapSubst : BoundedFractionField hWeightedBoundProperties η hR σ →ₐ[k] MvPowerSeries τ A.Ω :=
  ((substAlgHom hc).restrictScalars k).comp (taylorMapAlgHom hWeightedBoundProperties η hR A)

theorem taylorMapSubst_apply (x : BoundedFractionField hWeightedBoundProperties η hR σ) : taylorMapSubst hWeightedBoundProperties η hR A c hc x = subst c (taylorMap hWeightedBoundProperties η hR A x) := by
  simp [taylorMapSubst, taylorMapAlgHom_apply, substAlgHom_apply]

theorem taylorMapSubst_C (f : K) : taylorMapSubst hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (constBounded (σ := σ) hWeightedBoundProperties η hR f)) =
    C (baseFieldEmbedding hWeightedBoundProperties η hR A f) := by
  rw [taylorMapSubst_apply, taylorMap_C, subst_C]

theorem taylorMapSubst_X (i : σ) : taylorMapSubst hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩) =
    C (variableImage hWeightedBoundProperties η hR A i) + c i := by
  rw [taylorMapSubst_apply, taylorMap_X, subst_add hc, subst_C, subst_X hc]

theorem constantCoeff_taylorMapSubst (h0 : ∀ i, constantCoeff (c i) = 0) (x : BoundedFractionField hWeightedBoundProperties η hR σ) :
    constantCoeff (taylorMapSubst hWeightedBoundProperties η hR A c hc x) = A.ι x := by
  rw [taylorMapSubst_apply, constantCoeff_subst hc h0, constantCoeff_taylorMap]

theorem isBoundedOnPolydisc_taylorMapSubst [Finite τ] {r : ℝ} (hr : 0 ≤ r) (h0 : ∀ i, constantCoeff (c i) = 0)
    (hb : ∀ i, IsBoundedOnPolydisc A.w (fun _ => r) (c i) 1) (F : boundedSeries hWeightedBoundProperties η hR σ) :
    IsBoundedOnPolydisc A.w (fun _ => r) (taylorMapSubst hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) F))
      (Desingularization.SemistableReduction.BallPresentations.gaussNorm η (F : MvPowerSeries σ K)) := by
  rw [taylorMapSubst_apply, taylorMap_algebraMap]
  exact hWeightedBoundProperties.subst (fun _ => zero_le_one) (fun _ => hr) (isBoundedOnPolydisc_taylorShiftRingHom hWeightedBoundProperties η hR A F) (fun i => ⟨h0 i, hb i⟩)

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant

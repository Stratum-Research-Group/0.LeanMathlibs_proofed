import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

namespace UntiltFieldNorm

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem untiltField_one_ne_zero (hCy : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : (1 : UntiltField V ξ) ≠ 0 := by
  haveI := (hCy ξ hξ).2.1
  exact one_ne_zero

noncomputable def untiltFieldNormMonoidHom (hCy : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : UntiltField V ξ →* ℝ≥0 where
  toFun := untiltFieldNorm V ξ
  map_one' := by
    have h := (hCy ξ hξ).2.2.1 1 1
    rw [mul_one] at h
    have h0 : untiltFieldNorm V ξ 1 ≠ 0 := fun h0 => untiltField_one_ne_zero V hCy hξ (((hCy ξ hξ).2.2.2.2.1 1).1 h0)
    have : untiltFieldNorm V ξ 1 * 1 = untiltFieldNorm V ξ 1 * untiltFieldNorm V ξ 1 := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ h0 this).symm
  map_mul' := (hCy ξ hξ).2.2.1

theorem untiltFieldNormMonoidHom_apply (hCy : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNormMonoidHom V hCy hξ z = untiltFieldNorm V ξ z := rfl

end UntiltFieldNorm

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

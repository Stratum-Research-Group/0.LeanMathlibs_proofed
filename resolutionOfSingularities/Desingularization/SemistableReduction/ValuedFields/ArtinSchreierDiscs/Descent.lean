import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PthRoots
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] [IsAlgClosed P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

theorem descends (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)) {F G : series j P} (hG : IsBounded G)
    (h : F ^ p = subst w G) : ∃ G₁ : series j P, IsBounded G₁ ∧ F = subst w G₁ := by
  have := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.charP_powerSeries (j := j) (P := P) p
  have hv : Matrix.vecMul (fun a => subst w (pairing a G)) (Matrix.of fun a b => pairing b (w a)) = 0 := by
    funext l
    have h1 : pairing l (F ^ p) = 0 := by
      rw [pderiv_eq, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [h, hB.subst_eq, pderiv_comp hB.isAdmissible le_rfl zero_lt_one hG l] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, hB.subst_eq]
    exact h1
  have hdet : (Matrix.of fun a b => pairing b (w a)).det ≠ 0 := by
    intro h0
    apply hjac.1
    have : jacobian w = 0 := h0
    rw [this, _root_.map_zero]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  have hpd : ∀ a, pairing a G = 0 := fun a =>
    hB.map_injective (isBounded_pderiv hG a) hasBoundedCoeffs_zero (by rw [hB.map_zero]; exact congrFun hz a)
  obtain ⟨G₁, hG₁, hpow⟩ := exists_pthRoot (p := p) hG hpd
  refine ⟨G₁, hG₁, frobenius_inj (series j P) p ?_⟩
  rw [frobenius_def, frobenius_def, h, ← hpow, hB.map_pow hG₁]

theorem pow_descends (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)) (N : ℕ) {F G : series j P} (hF : IsBounded F) (hG : IsBounded G)
    (h : F ^ p ^ N = subst w G) : ∃ G₁ : series j P, IsBounded G₁ ∧ F = subst w G₁ := by
  induction N generalizing F G with
  | zero => exact ⟨G, hG, by simpa using h⟩
  | succ N ih =>
    rw [pow_succ, pow_mul] at h
    obtain ⟨G', hG', h'⟩ := hB.descends hjac hG h
    exact ih hF hG' h'

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

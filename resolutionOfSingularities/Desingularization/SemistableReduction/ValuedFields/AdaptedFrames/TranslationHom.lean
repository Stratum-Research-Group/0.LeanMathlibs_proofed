import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TransitionMatrixInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} {g : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → series j P}

noncomputable def translationHom (hact : U.IsAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖) :
    Matrix (Fin U.M) (Fin U.M) U.O :=
  (firstCoeffSeq U).map (translationSquared U (g : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1) * (secondCoeffSeq U).map U.taylorExpansion

variable (hact : U.IsAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖)

lemma blockTriangular_theta : IsTriangular (translationHom hact hh) := by
  intro a l hal
  rw [translationHom, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [Matrix.map_apply]
  rcases lt_or_ge a m with h | h
  · rw [transitionMatrix_zero U h, _root_.map_zero, zero_mul]
  · rw [transitionMatrixInv_zero U (lt_of_le_of_lt h hal), _root_.map_zero, mul_zero]

lemma diag_theta (a : Fin U.M) : (translationHom hact hh a a : series j P) = C (g (U.A a a) / U.A a a) := by
  rw [translationHom, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [Matrix.map_apply]
    have hc := (U.diag a).1
    have e1 : firstCoeffSeq U a a = ⟨U.A a a, U.le₁ hc⟩ := rfl
    have e2 : secondCoeffSeq U a a = ⟨(U.A a a)⁻¹, U.le₁ (inv_mem hc)⟩ := by
      rw [diag_transitionMatrixInv, e1]; rfl
    rw [MulMemClass.coe_mul, e1, e2, taylorTwo_constCoeff _ hc, taylor_constCoeff U _ (inv_mem hc), ← map_mul, div_eq_mul_inv]
    rfl
  · intro l _ hla
    simp only [Matrix.map_apply]
    rcases lt_or_gt_of_ne hla with h | h
    · rw [transitionMatrixInv_zero U h, _root_.map_zero, mul_zero]
    · rw [transitionMatrix_zero U h, _root_.map_zero, zero_mul]
  · simp

def variableInAlgebra (U : UnitData k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma X_algebra_eq (a : Fin U.M) : variableInAlgebra U a = ∑ l, fractionFieldAlgebra U (firstCoeffSeq U a l) * ⟨η (U.h l), U.hL (U.h l)⟩ := by
  apply Subtype.ext
  show U.x a = _
  rw [U.x_eq a]
  simp [fractionFieldAlgebra, firstCoeffSeq]

lemma eta_algebra_eq (l : Fin U.M) :
    (⟨η (U.h l), U.hL (U.h l)⟩ : U.AA) = ∑ b, fractionFieldAlgebra U (secondCoeffSeq U l b) * variableInAlgebra U b := by
  apply Subtype.ext
  show η (U.h l) = _
  rw [eta_eq U l]
  simp [fractionFieldAlgebra, variableInAlgebra]

lemma hom_X (a : Fin U.M) : H (U.jA (variableInAlgebra U a)) = ∑ l, U.jO (translationHom hact hh a l) * U.jA (variableInAlgebra U l) := by
  rw [X_algebra_eq, _root_.map_sum, _root_.map_sum]
  simp_rw [map_mul, algebraEmbedding_mem, smul_taylor hact hh, hact.2.1, eta_algebra_eq, _root_.map_sum, map_mul, algebraEmbedding_mem,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [translationHom, Matrix.mul_apply, _root_.map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.map_apply, map_mul]
  ring

lemma isIntegral_theta (a l : Fin U.M) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (translationHom hact hh a l : series j P) := by
  have key := U.orthO U.M (variableInAlgebra U) (fun l => (U.aff.1 l).2) (fun c hc i => U.orth c hc i)
    (fun l => translationHom hact hh a l) 1 zero_le_one
  have hn : ‖∑ l, U.jO (translationHom hact hh a l) * U.jA (variableInAlgebra U l)‖ ≤ 1 := by
    rw [← hom_X hact hh, hact.1]
    exact (norm_algebraEmbedding_le U _).trans (U.aff.1 a).2
  exact isIntegral_of_supNorm ((U.O_eq _).1 (translationHom hact hh a l).2) (key.1 hn l)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

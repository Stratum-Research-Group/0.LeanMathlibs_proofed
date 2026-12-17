import Desingularization.LogResolution.AdditivePolynomials.ConstantsApproximation
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma frameMatrix_blockTriangular : (frameMatrix U).BlockTriangular OrderDual.toDual := by
  intro a l h
  exact Subtype.ext (U.tri a l h)

lemma isUnit_frameMatrix_det : IsUnit (frameMatrix U).det := by
  rw [Matrix.det_of_lowerTriangular _ (frameMatrix_blockTriangular U), isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 ?_
  exact congrArg Subtype.val h

noncomputable def frameMatrixInv : Matrix (Fin U.M) (Fin U.M) P := ((frameMatrix U)⁻¹).map Subtype.val

lemma frameMatrixInv_mem_coeffField (l m : Fin U.M) : frameMatrixInv U l m ∈ U.K' := (((frameMatrix U)⁻¹) l m).2

lemma frameMatrixInv_eq_zero_of_lt (l m : Fin U.M) (h : l < m) : frameMatrixInv U l m = 0 := by
  have : Invertible (frameMatrix U) := Matrix.invertibleOfIsUnitDet _ (isUnit_frameMatrix_det U)
  have := Matrix.blockTriangular_inv_of_blockTriangular (frameMatrix_blockTriangular U) h
  simp [frameMatrixInv, this]

lemma sum_frameMatrix_mul_frameMatrixInv (a m : Fin U.M) : ∑ l, U.A a l * frameMatrixInv U l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.mul_nonsing_inv _ (isUnit_frameMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, U.A a l * frameMatrixInv U l m = ((∑ l, frameMatrix U a l * (frameMatrix U)⁻¹ l m : U.K') : P) := by simp [frameMatrixInv, frameMatrix]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma sum_frameMatrixInv_mul_frameMatrix (a m : Fin U.M) : ∑ l, frameMatrixInv U a l * U.A l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.nonsing_inv_mul _ (isUnit_frameMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, frameMatrixInv U a l * U.A l m = ((∑ l, (frameMatrix U)⁻¹ a l * frameMatrix U l m : U.K') : P) := by simp [frameMatrixInv, frameMatrix]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma map_generators_eq_sum_frameMatrixInv_mul_frame (l : Fin U.M) : η (U.h l) = ∑ m, frameMatrixInv U l m * U.x m := by
  simp_rw [U.x_eq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_frameMatrixInv_mul_frameMatrix]
  simp

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

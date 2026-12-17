import Desingularization.LogResolution.AdditivePolynomials.TwistedTaylor
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def subfieldToAffine : U.K' →+* U.AA where
  toFun c := ⟨c, U.aff.2.2.1 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ofAdjoinRange_subfieldToAffine (c : U.K') : U.jA (subfieldToAffine U c) = U.jO (U.taylor c) := U.compat c

def coeffMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma blockTriangular_coeffMatrix : (coeffMatrix U).BlockTriangular OrderDual.toDual := fun i l hil =>
  Subtype.ext (U.tri i l (OrderDual.toDual_lt_toDual.1 hil))

lemma det_coeffMatrix_ne_zero : (coeffMatrix U).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_coeffMatrix U)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

noncomputable def coeffMatrixInv : Matrix (Fin U.M) (Fin U.M) U.K' := (coeffMatrix U)⁻¹

lemma coeffMatrix_mul_coeffMatrixInv : coeffMatrix U * coeffMatrixInv U = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))

lemma coeffMatrixInv_mul_coeffMatrix : coeffMatrixInv U * coeffMatrix U = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))

lemma blockTriangular_coeffMatrixInv : (coeffMatrixInv U).BlockTriangular OrderDual.toDual := by
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_coeffMatrix U)

lemma coeffMatrix_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : coeffMatrix U a l = 0 :=
  blockTriangular_coeffMatrix U (OrderDual.toDual_lt_toDual.2 h)

lemma coeffMatrixInv_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : coeffMatrixInv U a l = 0 :=
  blockTriangular_coeffMatrixInv U (OrderDual.toDual_lt_toDual.2 h)

lemma coeffMatrixInv_diag (a : Fin U.M) : coeffMatrixInv U a a = (coeffMatrix U a a)⁻¹ := by
  have := congrFun (congrFun (coeffMatrix_mul_coeffMatrixInv U) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · exact eq_inv_of_mul_eq_one_right this
  · intro l _ hla
    rcases lt_or_gt_of_ne hla with h | h
    · rw [coeffMatrixInv_eq_zero_of_lt U h, mul_zero]
    · rw [coeffMatrix_eq_zero_of_lt U h, zero_mul]
  · simp

lemma map_generators_eq_sum_frame (l : Fin U.M) : η (U.h l) = ∑ b, ((coeffMatrixInv U l b : U.K') : P) * U.x b := by
  have hA : (coeffMatrix U).map (U.K'.subtype) = U.A := by ext a l; rfl
  have hx : U.x = U.A.mulVec fun m => η (U.h m) := funext fun a => by
    rw [U.x_eq a]; rfl
  have key : ((coeffMatrixInv U).map U.K'.subtype).mulVec U.x = fun m => η (U.h m) := by
    rw [hx, ← hA, Matrix.mulVec_mulVec, ← Matrix.map_mul, coeffMatrixInv_mul_coeffMatrix, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.one_mulVec]
  have := congrFun key l
  rw [← this]; rfl

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

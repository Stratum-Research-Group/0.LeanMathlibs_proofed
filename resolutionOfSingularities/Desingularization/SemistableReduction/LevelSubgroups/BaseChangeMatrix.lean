import Desingularization.SemistableReduction.LevelSubgroups.TwistedTaylorMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def baseToAffine : U.K' →+* U.AA where
  toFun c := ⟨c, U.aff.2.2.1 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma affinoidEmbedding_baseToAffine (c : U.K') : U.jA (baseToAffine U c) = U.jO (U.taylor c) := U.compat c

def baseMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma blockTriangular_baseMatrix : (baseMatrix U).BlockTriangular OrderDual.toDual := fun i l hil =>
  Subtype.ext (U.tri i l (OrderDual.toDual_lt_toDual.1 hil))

lemma det_baseMatrix_ne_zero : (baseMatrix U).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_baseMatrix U)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

noncomputable def baseMatrixInv : Matrix (Fin U.M) (Fin U.M) U.K' := (baseMatrix U)⁻¹

lemma baseMatrix_mul_baseMatrixInv : baseMatrix U * baseMatrixInv U = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_baseMatrix_ne_zero U))

lemma baseMatrixInv_mul_baseMatrix : baseMatrixInv U * baseMatrix U = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_baseMatrix_ne_zero U))

lemma blockTriangular_baseMatrixInv : (baseMatrixInv U).BlockTriangular OrderDual.toDual := by
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (det_baseMatrix_ne_zero U))
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_baseMatrix U)

lemma baseMatrix_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : baseMatrix U a l = 0 :=
  blockTriangular_baseMatrix U (OrderDual.toDual_lt_toDual.2 h)

lemma baseMatrixInv_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : baseMatrixInv U a l = 0 :=
  blockTriangular_baseMatrixInv U (OrderDual.toDual_lt_toDual.2 h)

lemma baseMatrixInv_diag (a : Fin U.M) : baseMatrixInv U a a = (baseMatrix U a a)⁻¹ := by
  have := congrFun (congrFun (baseMatrix_mul_baseMatrixInv U) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · exact eq_inv_of_mul_eq_one_right this
  · intro l _ hla
    rcases lt_or_gt_of_ne hla with h | h
    · rw [baseMatrixInv_eq_zero_of_lt U h, mul_zero]
    · rw [baseMatrix_eq_zero_of_lt U h, zero_mul]
  · simp

lemma eta_gen_eq_sum_baseMatrixInv_mul_frame (l : Fin U.M) : η (U.h l) = ∑ b, ((baseMatrixInv U l b : U.K') : P) * U.x b := by
  have hA : (baseMatrix U).map (U.K'.subtype) = U.A := by ext a l; rfl
  have hx : U.x = U.A.mulVec fun m => η (U.h m) := funext fun a => by
    rw [U.x_eq a]; rfl
  have key : ((baseMatrixInv U).map U.K'.subtype).mulVec U.x = fun m => η (U.h m) := by
    rw [hx, ← hA, Matrix.mulVec_mulVec, ← Matrix.map_mul, baseMatrixInv_mul_baseMatrix, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.one_mulVec]
  have := congrFun key l
  rw [← this]; rfl

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix

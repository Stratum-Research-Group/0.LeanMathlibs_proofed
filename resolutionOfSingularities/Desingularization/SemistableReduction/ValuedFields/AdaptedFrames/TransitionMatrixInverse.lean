import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SecondOrderTaylor
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def fractionFieldAlgebra : U.K' →+* U.AA where
  toFun c := ⟨c, U.aff.2.2.1 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma algebraEmbedding_mem (c : U.K') : U.jA (fractionFieldAlgebra U c) = U.jO (U.taylorExpansion c) := U.compat c

def firstCoeffSeq : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma blockTriangular_transitionMatrix : (firstCoeffSeq U).BlockTriangular OrderDual.toDual := fun i l hil =>
  Subtype.ext (U.tri i l (OrderDual.toDual_lt_toDual.1 hil))

lemma det_transitionMatrix_ne_zero : (firstCoeffSeq U).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_transitionMatrix U)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

noncomputable def secondCoeffSeq : Matrix (Fin U.M) (Fin U.M) U.K' := (firstCoeffSeq U)⁻¹

lemma transitionMatrix_mul_inv : firstCoeffSeq U * secondCoeffSeq U = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_transitionMatrix_ne_zero U))

lemma transitionMatrixInv_mul : secondCoeffSeq U * firstCoeffSeq U = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_transitionMatrix_ne_zero U))

lemma blockTriangular_transitionMatrixInv : (secondCoeffSeq U).BlockTriangular OrderDual.toDual := by
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (det_transitionMatrix_ne_zero U))
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_transitionMatrix U)

lemma transitionMatrix_zero {a l : Fin U.M} (h : a < l) : firstCoeffSeq U a l = 0 :=
  blockTriangular_transitionMatrix U (OrderDual.toDual_lt_toDual.2 h)

lemma transitionMatrixInv_zero {a l : Fin U.M} (h : a < l) : secondCoeffSeq U a l = 0 :=
  blockTriangular_transitionMatrixInv U (OrderDual.toDual_lt_toDual.2 h)

lemma diag_transitionMatrixInv (a : Fin U.M) : secondCoeffSeq U a a = (firstCoeffSeq U a a)⁻¹ := by
  have := congrFun (congrFun (transitionMatrix_mul_inv U) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · exact eq_inv_of_mul_eq_one_right this
  · intro l _ hla
    rcases lt_or_gt_of_ne hla with h | h
    · rw [transitionMatrixInv_zero U h, mul_zero]
    · rw [transitionMatrix_zero U h, zero_mul]
  · simp

lemma eta_eq (l : Fin U.M) : η (U.h l) = ∑ b, ((secondCoeffSeq U l b : U.K') : P) * U.x b := by
  have hA : (firstCoeffSeq U).map (U.K'.subtype) = U.A := by ext a l; rfl
  have hx : U.x = U.A.mulVec fun m => η (U.h m) := funext fun a => by
    rw [U.x_eq a]; rfl
  have key : ((secondCoeffSeq U).map U.K'.subtype).mulVec U.x = fun m => η (U.h m) := by
    rw [hx, ← hA, Matrix.mulVec_mulVec, ← Matrix.map_mul, transitionMatrixInv_mul, Matrix.map_one _ (_root_.map_zero _)
      (map_one _), Matrix.one_mulVec]
  have := congrFun key l
  rw [← this]; rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

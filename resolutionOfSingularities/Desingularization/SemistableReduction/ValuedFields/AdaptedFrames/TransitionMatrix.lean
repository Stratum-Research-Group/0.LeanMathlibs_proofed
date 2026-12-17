import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueAlgebraEmbedding
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def algebraOverResidueField : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma stepMatrix_blockTriangular : (algebraOverResidueField U).BlockTriangular OrderDual.toDual := by
  intro a l h
  exact Subtype.ext (U.tri a l h)

lemma stepMatrix_det : IsUnit (algebraOverResidueField U).det := by
  rw [Matrix.det_of_lowerTriangular _ (stepMatrix_blockTriangular U), isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 ?_
  exact congrArg Subtype.val h

noncomputable def boundedModule : Matrix (Fin U.M) (Fin U.M) P := ((algebraOverResidueField U)⁻¹).map Subtype.val

lemma transitionMatrix_mem (l m : Fin U.M) : boundedModule U l m ∈ U.K' := (((algebraOverResidueField U)⁻¹) l m).2

lemma transitionMatrix_upperTriangular (l m : Fin U.M) (h : l < m) : boundedModule U l m = 0 := by
  have : Invertible (algebraOverResidueField U) := Matrix.invertibleOfIsUnitDet _ (stepMatrix_det U)
  have := Matrix.blockTriangular_inv_of_blockTriangular (stepMatrix_blockTriangular U) h
  simp [boundedModule, this]

lemma mul_transitionMatrix (a m : Fin U.M) : ∑ l, U.A a l * boundedModule U l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.mul_nonsing_inv _ (stepMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, U.A a l * boundedModule U l m = ((∑ l, algebraOverResidueField U a l * (algebraOverResidueField U)⁻¹ l m : U.K') : P) := by simp [boundedModule, algebraOverResidueField]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma transitionMatrix_mul (a m : Fin U.M) : ∑ l, boundedModule U a l * U.A l m = if a = m then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin U.M) (Fin U.M) U.K' => ((X a m : U.K') : P))
    (Matrix.nonsing_inv_mul _ (stepMatrix_det U))
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  calc ∑ l, boundedModule U a l * U.A l m = ((∑ l, (algebraOverResidueField U)⁻¹ a l * algebraOverResidueField U l m : U.K') : P) := by simp [boundedModule, algebraOverResidueField]
    _ = _ := by rw [h]; split_ifs <;> simp

lemma correctionFactor_spec (l : Fin U.M) : η (U.h l) = ∑ m, boundedModule U l m * U.x m := by
  simp_rw [U.x_eq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, transitionMatrix_mul]
  simp

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

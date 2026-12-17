import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PairInvariantFrame

section
variable {m : ℕ} {R : Type u} [Field R]

def leadingTerm (X : Matrix (Fin m) (Fin m) R) : Prop := ∀ a l, a < l → X a l = 0

lemma leadingTerm.mul_mem {X Y : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hY : leadingTerm Y) : leadingTerm (X * Y) := by
  intro a l hal
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge a k with h | h
  · rw [hX a k h, zero_mul]
  · rw [hY k l (lt_of_le_of_lt h hal), mul_zero]

lemma leadingTerm.diag_mul {X Y : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hY : leadingTerm Y) (a : Fin m) :
    (X * Y) a a = X a a * Y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hY k a h, mul_zero]
    · rw [hX a k h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma leadingTerm.det_ne_zero {X : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hd : ∀ a, X a a ≠ 0) :
    X.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular X (fun i j h => hX i j h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hd a

lemma leadingTerm.isUnit {X : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hd : ∀ a, X a a ≠ 0) :
    IsUnit X.det := isUnit_iff_ne_zero.2 (hX.det_ne_zero hd)

lemma leadingTerm.inv_mem {X : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hd : ∀ a, X a a ≠ 0) : leadingTerm X⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet X (hX.isUnit hd)
  have hb : X.BlockTriangular OrderDual.toDual := fun i j h => hX i j h
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  intro a l hal
  exact this hal

lemma leadingTerm.diag_inv {X : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hd : ∀ a, X a a ≠ 0) (a : Fin m) :
    X⁻¹ a a = (X a a)⁻¹ := by
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv X (hX.isUnit hd)) a) a
  rw [hX.diag_mul (hX.inv_mem hd), Matrix.one_apply_eq] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma leadingTerm.diag_mul_inv {X Y : Matrix (Fin m) (Fin m) R} (hX : leadingTerm X) (hY : leadingTerm Y)
    (hd : ∀ a, Y a a ≠ 0) (he : ∀ a, X a a = Y a a) (a : Fin m) : (X * Y⁻¹) a a = 1 := by
  rw [hX.diag_mul (hY.inv_mem hd), hY.diag_inv hd, he, mul_inv_cancel₀ (hd a)]

end

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma tsub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_mul_apply_le {X Y : Matrix (Fin m) (Fin m) E} (a l : Fin m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖X a k * Y k l‖ ≤ C) : ‖(X * Y) a l‖ ≤ C := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

lemma near_mono {A B : Matrix (Fin m) (Fin m) E} {ρ σ : ℝ} (h : LiesWithin A B ρ) (hle : ρ ≤ σ) :
    LiesWithin A B σ := fun a l => ⟨(h a l).1.trans hle, (h a l).2.trans hle⟩

lemma map_inv_eq {F : Type u} [Field F] (ι : E →+* F) (X : Matrix (Fin m) (Fin m) E)
    (hX : IsUnit X.det) : (X.map ι)⁻¹ = X⁻¹.map ι := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv X hX, Matrix.map_one _ (map_zero ι) (map_one ι)]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PairInvariantFrame

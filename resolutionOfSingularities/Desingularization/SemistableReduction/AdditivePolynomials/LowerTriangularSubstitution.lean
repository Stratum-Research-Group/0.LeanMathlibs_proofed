import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}

lemma linearSubst_X (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    linearSubst g (X a) = ∑ l, C (g a l) * X l := by
  simp [linearSubst]

lemma linearSubst_C (g : Matrix (Fin m) (Fin m) R) (r : R) : linearSubst g (C r) = C r := by
  simp [linearSubst]

lemma linearSubst_linearSubst (g g' : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m) R) :
    linearSubst g (linearSubst g' P) = linearSubst (g' * g) P := by
  have : (linearSubst g).comp (linearSubst g') = linearSubst (g' * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, linearSubst_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [← this]
  rfl

lemma linearSubst_one (P : MvPolynomial (Fin m) R) : linearSubst (1 : Matrix (Fin m) (Fin m) R) P = P := by
  have : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [linearSubst_X]
    simp [Matrix.one_apply, apply_ite C]
  rw [this]
  rfl

lemma map_linearSubst (f : R →+* S) (g : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m) R) :
    map f (linearSubst g P) = linearSubst (g.map f) (map f P) := by
  have : (map f).comp (linearSubst g).toRingHom = (linearSubst (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro a
      simp [linearSubst_X, map_sum, Matrix.map_apply]
  exact RingHom.congr_fun this P

end

section
variable {F : Type*} [Field F] {m : ℕ}

def IsLowerTriangular (M : Matrix (Fin m) (Fin m) F) : Prop := ∀ a l, a < l → M a l = 0

lemma matrix_isLowerTriangular_of_isLowerTriangular {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) : M.IsLowerTriangular :=
  fun i j hij => h i j (by simpa using hij)

lemma det_ne_zero_of_isLowerTriangular {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) (hd : ∀ a, M a a ≠ 0) :
    M.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular M (matrix_isLowerTriangular_of_isLowerTriangular h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hd a

lemma isLowerTriangular_inv {M : Matrix (Fin m) (Fin m) F} (h : IsLowerTriangular M) (hd : ∀ a, M a a ≠ 0) : IsLowerTriangular M⁻¹ := by
  let _ := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular h hd))
  have := Matrix.blockTriangular_inv_of_blockTriangular (matrix_isLowerTriangular_of_isLowerTriangular h)
  intro a l hal
  exact this (by simpa using hal)

lemma isLowerTriangular_mul {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) : IsLowerTriangular (A * B) := by
  intro a l hal
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge a k with h | h
  · rw [hA a k h, zero_mul]
  · rw [hB k l (lt_of_le_of_lt h hal), mul_zero]

lemma mul_apply_diag_of_isLowerTriangular {A B : Matrix (Fin m) (Fin m) F} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) (a : Fin m) :
    (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hB k a h, mul_zero]
  · rw [hA a k h, zero_mul]

lemma isUnitriangular_mul_inv_of_diag_eq {M₁ M₂ : Matrix (Fin m) (Fin m) F} (h1 : IsLowerTriangular M₁) (h2 : IsLowerTriangular M₂)
    (hd : ∀ a, M₁ a a = M₂ a a) (hd2 : ∀ a, M₂ a a ≠ 0) : IsUnitriangular (M₁ * M₂⁻¹) := by
  have hi := isLowerTriangular_inv h2 hd2
  have hu : IsUnit M₂.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular h2 hd2)
  refine ⟨fun a => ?_, isLowerTriangular_mul h1 hi⟩
  rw [mul_apply_diag_of_isLowerTriangular h1 hi, hd]
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M₂ hu) a) a
  rwa [mul_apply_diag_of_isLowerTriangular h2 hi, Matrix.one_apply_eq] at this

end

section
variable {E H : Type u} [Field E] [Field H] {m : ℕ}

lemma map_smul (T : E →+* H) (c : E) (P : MvPolynomial (Fin m) E) :
    map T (c • P) = T c • map T P := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

lemma map_mem_span_image (T : E →+* H) {S : Set (MvPolynomial (Fin m) E)} {P : MvPolynomial (Fin m) E}
    (h : P ∈ Submodule.span E S) : map T P ∈ Submodule.span H (map T '' S) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

lemma eq_sum_pivot_coeff_smul_of_mem_span {d : ℕ} (F : Fin d → MvPolynomial (Fin m) H) (β : Fin d → Fin m →₀ ℕ)
    (hp : ∀ s s', coeff (β s') (F s) = if s = s' then 1 else 0) (Q : MvPolynomial (Fin m) H)
    (hQ : Q ∈ Submodule.span H (Set.range F)) : Q = ∑ s, coeff (β s) Q • F s := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun H).1 hQ
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, hp]

lemma matrix_map_mul_map_inv (T : E →+* H) (M : Matrix (Fin m) (Fin m) E) (huM : IsUnit M.det) :
    M.map T * M⁻¹.map T = 1 := by
  have := congrArg T.mapMatrix (Matrix.mul_nonsing_inv _ huM)
  rwa [map_mul, map_one] at this

lemma linearSubst_inv_map_mem_span (T : E →+* H) (I : Set (MvPolynomial (Fin m) E)) (M : Matrix (Fin m) (Fin m) E)
    (huM : IsUnit M.det) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E) (β : Fin d → Fin m →₀ ℕ)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s)
    (w : MvPolynomial (Fin m) H) (hw : w ∈ Submodule.span H (map T '' I)) :
    linearSubst (M⁻¹.map T) w ∈ Submodule.span H (Set.range fun s' => map T (G s')) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    rw [← map_linearSubst]
    have hv : linearSubst M (linearSubst M⁻¹ P) ∈ Submodule.span E I := by
      rw [linearSubst_linearSubst, Matrix.nonsing_inv_mul _ huM, linearSubst_one]
      exact Submodule.subset_span hP
    rw [hGsp _ hv, map_sum]
    refine Submodule.sum_mem _ fun s' _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [_root_.map_smul]
    exact Submodule.smul_mem _ _ hx

theorem linearSubst_map_eq_sum_pivot_coeff_smul (T₁ T₂ : E →+* H) (I : Set (MvPolynomial (Fin m) E))
    (hI : ∀ P ∈ I, ∀ α, T₁ (P.coeff α) = T₂ (P.coeff α)) (M : Matrix (Fin m) (Fin m) E)
    (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0) {d : ℕ}
    (G : Fin d → MvPolynomial (Fin m) E) (β : Fin d → Fin m →₀ ℕ)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGp : ∀ s s', coeff (β s') (G s) = if s = s' then 1 else 0)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s) (s : Fin d) :
    linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s)) =
      ∑ s', coeff (β s') (linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s))) • map T₂ (G s') := by
  have hM2 : IsLowerTriangular (M.map T₂) := fun a l h => by simp [Matrix.map_apply, hM a l h]
  have hM2d : ∀ a, (M.map T₂) a a ≠ 0 := fun a => by
    simp only [Matrix.map_apply]
    exact (map_ne_zero T₂).2 (hMd a)
  have hu₂ : IsUnit (M.map T₂).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM2 hM2d)
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM hMd)
  have hN := matrix_map_mul_map_inv T₂ M huM
  set Q := linearSubst (M.map T₁ * (M.map T₂)⁻¹) (map T₁ (G s)) with hQdef
  have e1 : linearSubst (M.map T₂) Q = map T₁ (linearSubst M (G s)) := by
    rw [hQdef, linearSubst_linearSubst, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one, map_linearSubst]
  have e2 : Q = linearSubst (M⁻¹.map T₂) (linearSubst (M.map T₂) Q) := by
    rw [linearSubst_linearSubst, hN, linearSubst_one]
  have himg : map T₁ '' I = map T₂ '' I := by
    refine Set.image_congr fun P hP => ?_
    ext α
    simp [coeff_map, hI P hP α]
  have hspan : linearSubst (M.map T₂) Q ∈ Submodule.span H (map T₂ '' I) := by
    rw [e1, ← himg]
    exact map_mem_span_image T₁ (hGV s)
  have hQs : Q ∈ Submodule.span H (Set.range fun s' => map T₂ (G s')) := by
    rw [e2]
    exact linearSubst_inv_map_mem_span T₂ I M huM G β hGsp _ hspan
  refine eq_sum_pivot_coeff_smul_of_mem_span (fun s' => map T₂ (G s')) β (fun s₁ s₂ => ?_) Q hQs
  simp only [coeff_map, hGp]
  split_ifs <;> simp
end
end Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

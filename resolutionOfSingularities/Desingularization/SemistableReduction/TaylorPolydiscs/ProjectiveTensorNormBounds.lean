import Desingularization.SemistableReduction.TaylorPolydiscs.ProjectiveTensorNorm
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]

theorem projectiveTensorNorm_le_of_fintype_tmul_sum_eq {z : E ⊗[P] N} {ι : Type*} [Fintype ι] {y : ι → E} {n : ι → N}
    (h : z = ∑ i, y i ⊗ₜ[P] n i) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖y i‖ * ‖n i‖ ≤ C) :
    projectiveTensorNorm P z ≤ C := by
  let e := Fintype.equivFin ι
  refine projectiveTensorNorm_le_of_tmul_sum_eq (y := y ∘ e.symm) (n := n ∘ e.symm) ?_ hC fun t => hb _
  rw [h]
  exact (Fintype.sum_equiv e.symm (fun t => y (e.symm t) ⊗ₜ[P] n (e.symm t))
    (fun i => y i ⊗ₜ[P] n i) (fun t => rfl)).symm

theorem projectiveTensorNorm_le_of_isNormOrthonormal {a : ℕ} {v : Fin a → E} (hv : IsNormOrthonormal (P := P) v) {mm : Fin a → N}
    {z : E ⊗[P] N} (h : z = ∑ r, v r ⊗ₜ[P] mm r) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, ‖mm r‖ ≤ C) :
    projectiveTensorNorm P z ≤ C :=
  projectiveTensorNorm_le_of_tmul_sum_eq h hC fun r => (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans (hb r)

theorem projectiveTensorNorm_zero : projectiveTensorNorm P (0 : E ⊗[P] N) = 0 :=
  le_antisymm (projectiveTensorNorm_le_of_tmul_sum_eq (m := 0) (y := Fin.elim0) (n := Fin.elim0) (by simp) le_rfl
    (fun t => t.elim0)) (projectiveTensorNorm_nonneg _)

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)

include hE in
theorem isNormOrthonormal_single {u : E} (hu : ‖u‖ = 1) : IsNormOrthonormal (P := P) (fun _ : Fin 1 => u) := by
  refine ⟨fun _ => hu.le, fun c i => ?_⟩
  rw [Fin.sum_univ_one, norm_smul_eq_mul hE, hu, mul_one, Subsingleton.elim i 0]

include hE hN hsph hon

theorem projectiveTensorNorm_tmul (x : E) (n : N) : projectiveTensorNorm P (x ⊗ₜ[P] n) = ‖x‖ * ‖n‖ := by
  by_cases hx : x = 0
  · subst hx; rw [TensorProduct.zero_tmul, norm_zero, zero_mul]; exact projectiveTensorNorm_zero
  obtain ⟨l, hl⟩ := hon ‖x‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [norm_zero] at hl; exact hx (norm_eq_zero.1 hl.symm)
  set u := l⁻¹ • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul_eq_mul hE, norm_inv, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hor : IsNormOrthonormal (P := P) (fun _ : Fin 1 => u) := isNormOrthonormal_single hE hu
  have heq : x ⊗ₜ[P] n = ∑ r : Fin 1, (fun _ => u) r ⊗ₜ[P] (fun _ => l • n) r := by
    simp only [Fin.sum_univ_one]
    rw [← TensorProduct.smul_tmul, hu_def, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  refine le_antisymm (projectiveTensorNorm_le_of_isNormOrthonormal hor heq (by positivity) fun _ => ?_) ?_
  · rw [norm_smul_eq_mul hN, hl]
  · have := norm_coeff_le_projectiveTensorNorm hE hN hsph hon _ hor _ heq 0
    rwa [norm_smul_eq_mul hN, hl] at this

theorem projectiveTensorNorm_add_le_max (z z' : E ⊗[P] N) : projectiveTensorNorm P (z + z') ≤ max (projectiveTensorNorm P z) (projectiveTensorNorm P z') := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z'
  refine projectiveTensorNorm_le_of_tmul_sum_eq (y := Fin.append v v') (n := Fin.append mm mm') ?_
    (le_max_of_le_left (projectiveTensorNorm_nonneg _)) fun t => ?_
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  · induction t using Fin.addCases with
    | left r =>
      simp only [Fin.append_left]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans
        ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl r).trans (le_max_left _ _))
    | right r =>
      simp only [Fin.append_right]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv'.1 r)).trans
        ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v' hv' mm' rfl r).trans (le_max_right _ _))

theorem eq_zero_of_projectiveTensorNorm_eq_zero {z : E ⊗[P] N} (h : projectiveTensorNorm P z = 0) : z = 0 := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z
  have hm : ∀ r, mm r = 0 := fun r =>
    norm_le_zero_iff.1 ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl r).trans h.le)
  simp [hm]

theorem projectiveTensorNorm_mul_le (z z' : E ⊗[P] N) : projectiveTensorNorm P (z * z') ≤ projectiveTensorNorm P z * projectiveTensorNorm P z' := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z'
  refine projectiveTensorNorm_le_of_fintype_tmul_sum_eq (ι := Fin d × Fin d') (y := fun p => v p.1 * v' p.2)
    (n := fun p => mm p.1 * mm' p.2) ?_ (mul_nonneg (projectiveTensorNorm_nonneg _) (projectiveTensorNorm_nonneg _)) fun p => ?_
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  · rw [norm_mul, norm_mul]
    have h1 := norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl p.1
    have h2 := norm_coeff_le_projectiveTensorNorm hE hN hsph hon v' hv' mm' rfl p.2
    calc ‖v p.1‖ * ‖v' p.2‖ * (‖mm p.1‖ * ‖mm' p.2‖) ≤ 1 * 1 * (‖mm p.1‖ * ‖mm' p.2‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hv.1 _) (hv'.1 _) (norm_nonneg _) zero_le_one)
            (by positivity)
      _ ≤ _ := by
          rw [one_mul, one_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) (projectiveTensorNorm_nonneg _)

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

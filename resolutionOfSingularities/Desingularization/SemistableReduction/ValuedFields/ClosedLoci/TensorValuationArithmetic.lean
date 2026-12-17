import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorValuation
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]

theorem valuation_le_of_fintype {z : E ⊗[P] N} {ι : Type*} [Fintype ι] {y : ι → E} {n : ι → N}
    (h : z = ∑ i, y i ⊗ₜ[P] n i) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖y i‖ * ‖n i‖ ≤ C) :
    nu P z ≤ C := by
  let e := Fintype.equivFin ι
  refine valuation_le (y := y ∘ e.symm) (n := n ∘ e.symm) ?_ hC fun t => hb _
  rw [h]
  exact (Fintype.sum_equiv e.symm (fun t => y (e.symm t) ⊗ₜ[P] n (e.symm t))
    (fun i => y i ⊗ₜ[P] n i) (fun t => rfl)).symm

theorem valuation_of_isOrthogonal {a : ℕ} {v : Fin a → E} (hv : IsOrthogonal (P := P) v) {mm : Fin a → N}
    {z : E ⊗[P] N} (h : z = ∑ r, v r ⊗ₜ[P] mm r) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, ‖mm r‖ ≤ C) :
    nu P z ≤ C :=
  valuation_le h hC fun r => (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans (hb r)

theorem valuation_zero : nu P (0 : E ⊗[P] N) = 0 :=
  le_antisymm (valuation_le (m := 0) (y := Fin.elim0) (n := Fin.elim0) (by simp) le_rfl
    (fun t => t.elim0)) (valuation_nonneg _)

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)

include hE in
theorem isOrthogonal_single {u : E} (hu : ‖u‖ = 1) : IsOrthogonal (P := P) (fun _ : Fin 1 => u) := by
  refine ⟨fun _ => hu.le, fun c i => ?_⟩
  rw [Fin.sum_univ_one, norm_smul_eq_mul hE, hu, mul_one, Subsingleton.elim i 0]

include hE hN hsph hon

theorem valuation_tmul (x : E) (n : N) : nu P (x ⊗ₜ[P] n) = ‖x‖ * ‖n‖ := by
  by_cases hx : x = 0
  · subst hx; rw [TensorProduct.zero_tmul, norm_zero, zero_mul]; exact valuation_zero
  obtain ⟨l, hl⟩ := hon ‖x‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [norm_zero] at hl; exact hx (norm_eq_zero.1 hl.symm)
  set u := l⁻¹ • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul_eq_mul hE, norm_inv, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hor : IsOrthogonal (P := P) (fun _ : Fin 1 => u) := isOrthogonal_single hE hu
  have heq : x ⊗ₜ[P] n = ∑ r : Fin 1, (fun _ => u) r ⊗ₜ[P] (fun _ => l • n) r := by
    simp only [Fin.sum_univ_one]
    rw [← TensorProduct.smul_tmul, hu_def, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  refine le_antisymm (valuation_of_isOrthogonal hor heq (by positivity) fun _ => ?_) ?_
  · rw [norm_smul_eq_mul hN, hl]
  · have := le_valuation hE hN hsph hon _ hor _ heq 0
    rwa [norm_smul_eq_mul hN, hl] at this

theorem valuation_add (z z' : E ⊗[P] N) : nu P (z + z') ≤ max (nu P z) (nu P z') := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_orthogonal_representation hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_orthogonal_representation hE hN hsph hon z'
  refine valuation_le (y := Fin.append v v') (n := Fin.append mm mm') ?_
    (le_max_of_le_left (valuation_nonneg _)) fun t => ?_
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  · induction t using Fin.addCases with
    | left r =>
      simp only [Fin.append_left]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans
        ((le_valuation hE hN hsph hon v hv mm rfl r).trans (le_max_left _ _))
    | right r =>
      simp only [Fin.append_right]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv'.1 r)).trans
        ((le_valuation hE hN hsph hon v' hv' mm' rfl r).trans (le_max_right _ _))

theorem valuation_eq_zero {z : E ⊗[P] N} (h : nu P z = 0) : z = 0 := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_orthogonal_representation hE hN hsph hon z
  have hm : ∀ r, mm r = 0 := fun r =>
    norm_le_zero_iff.1 ((le_valuation hE hN hsph hon v hv mm rfl r).trans h.le)
  simp [hm]

theorem valuation_mul_le (z z' : E ⊗[P] N) : nu P (z * z') ≤ nu P z * nu P z' := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_orthogonal_representation hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_orthogonal_representation hE hN hsph hon z'
  refine valuation_le_of_fintype (ι := Fin d × Fin d') (y := fun p => v p.1 * v' p.2)
    (n := fun p => mm p.1 * mm' p.2) ?_ (mul_nonneg (valuation_nonneg _) (valuation_nonneg _)) fun p => ?_
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  · rw [norm_mul, norm_mul]
    have h1 := le_valuation hE hN hsph hon v hv mm rfl p.1
    have h2 := le_valuation hE hN hsph hon v' hv' mm' rfl p.2
    calc ‖v p.1‖ * ‖v' p.2‖ * (‖mm p.1‖ * ‖mm' p.2‖) ≤ 1 * 1 * (‖mm p.1‖ * ‖mm' p.2‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hv.1 _) (hv'.1 _) (norm_nonneg _) zero_le_one)
            (by positivity)
      _ ≤ _ := by
          rw [one_mul, one_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) (valuation_nonneg _)

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

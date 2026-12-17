import Desingularization.SemistableReduction.TaylorPolydiscs.AevalNormEstimate
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

open MvPolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

def closedUnitBall : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem exists_map_closedUnitBall_subtype_eq (f : MvPolynomial (Fin m) P) (hf : ∀ I, ‖f.coeff I‖ ≤ 1) :
    ∃ F : MvPolynomial (Fin m) (closedUnitBall (P := P)), map (closedUnitBall (P := P)).subtype F = f := by
  have : f ∈ Set.range (map (closedUnitBall (P := P)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hf I⟩, rfl⟩
  exact this

theorem exists_eq_mul_add_remainder_norm_quotient_le (mo : MonomialOrder (Fin m)) {b₁ : MvPolynomial (Fin m) P}
    (hb : ∀ J, ‖b₁.coeff J‖ ≤ 1) (hl : ‖mo.leadingCoeff b₁‖ = 1) (e : MvPolynomial (Fin m) P) :
    ∃ q r : MvPolynomial (Fin m) P, e = q * b₁ + r ∧ (∀ c ∈ r.support, ¬ mo.degree b₁ ≤ c) ∧
      ∀ I, ∃ J, ‖q.coeff I‖ ≤ ‖e.coeff J‖ := by
  classical
  by_cases he : e = 0
  · exact ⟨0, 0, by simp [he], by simp, fun I => ⟨0, by simp⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image e.support (fun I => ‖e.coeff I‖)
    (support_nonempty.2 he)
  have hs : e.coeff K ≠ 0 := mem_support_iff.1 hK
  have hmax' : ∀ I, ‖e.coeff I‖ ≤ ‖e.coeff K‖ := fun I => by
    by_cases hI : I ∈ e.support
    · exact hmax I hI
    · rw [notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  obtain ⟨E0, hE0⟩ := exists_map_closedUnitBall_subtype_eq (C (e.coeff K)⁻¹ * e) (fun I => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' I) (norm_nonneg _))
  obtain ⟨B1, hB1⟩ := exists_map_closedUnitBall_subtype_eq b₁ hb
  have hsupp : B1.support = b₁.support := by
    rw [← hB1, support_map_of_injective _ (fun a b h => Subtype.ext h)]
  have hdeg : mo.degree B1 = mo.degree b₁ := by simp only [MonomialOrder.degree, hsupp]
  have hunit : IsUnit (mo.leadingCoeff B1) := by
    have hv : ((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P) = mo.leadingCoeff b₁ := by
      simp only [MonomialOrder.leadingCoeff, hdeg, ← hB1, coeff_map]; rfl
    have h1 : ‖((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P)‖ = 1 := hv ▸ hl
    have h0 : ((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine isUnit_iff_exists_inv.2 ⟨⟨((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    · simp [h0]
  obtain ⟨g, r, hgr, -, hr⟩ := mo.div_single hunit E0
  refine ⟨C (e.coeff K) * map (closedUnitBall (P := P)).subtype g,
    C (e.coeff K) * map (closedUnitBall (P := P)).subtype r, ?_, ?_, ?_⟩
  · have := congrArg (map (closedUnitBall (P := P)).subtype) hgr
    rw [hE0, map_add, map_mul, hB1] at this
    calc e = C (e.coeff K) * (C (e.coeff K)⁻¹ * e) := by
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1, one_mul]
      _ = _ := by rw [this]; ring
  · intro c hc
    rw [← hdeg]
    apply hr c
    rw [mem_support_iff] at hc ⊢
    intro h0; apply hc; rw [coeff_C_mul, coeff_map, h0]; simp
  · intro I; refine ⟨K, ?_⟩
    rw [coeff_C_mul, coeff_map, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (g.coeff I).2

end
end Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ApproximatePowerBasis
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}
  {s : Fin e → M}

theorem norm_coeff_le_norm_aeval
    (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) : ‖((a.coeff I : K') : M)‖ ≤ ‖aeval s a‖ := by
  have := hG (MvPolynomial.map (algebraMap K' M) a)
    (fun J => by rw [coeff_map]; exact (a.coeff J).2) I
  rw [coeff_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at this
  exact this

theorem norm_aeval_le_of_norm_coeff_le (hs1 : ∀ i, ‖s i‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (a : MvPolynomial (Fin e) K')
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ ≤ C) : ‖aeval s a‖ ≤ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [norm_mul]
  have hp : ‖∏ i ∈ d.support, s i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc ‖(algebraMap K' M) (a.coeff d)‖ * ‖∏ i ∈ d.support, s i ^ d i‖ ≤ C * 1 :=
        mul_le_mul (h d) hp (norm_nonneg _) hC
    _ = C := mul_one C

theorem aeval_mem_of_le {E : Subfield M} (hKE : K' ≤ E) (hsE : ∀ i, s i ∈ E)
    (a : MvPolynomial (Fin e) K') : aeval s a ∈ E := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact E.sum_mem fun d _ => E.mul_mem (hKE (a.coeff d).2)
    (prod_mem fun i _ => pow_mem (hsE i) _)

variable (K' s) in
def unitDenominatorFractions : Set M :=
  {x | ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h}

theorem ne_zero_of_norm_eq_one {x : M} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

variable (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem exists_norm_aeval_C_inv_mul_eq_one {a : MvPolynomial (Fin e) K'} (ha : aeval s a ≠ 0) :
    ∃ c : K', c ≠ 0 ∧ ‖aeval s (C c⁻¹ * a)‖ = 1 := by
  classical
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp)
  obtain ⟨I, hI, hmax⟩ := a.support.exists_max_image (fun I => ‖((a.coeff I : K') : M)‖)
    (by obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 ha0; exact ⟨d, mem_support_iff.2 hd⟩)
  have hc0 : a.coeff I ≠ 0 := mem_support_iff.1 hI
  have hcM : ((a.coeff I : K') : M) ≠ 0 := by exact_mod_cast hc0
  have hpos : 0 < ‖((a.coeff I : K') : M)‖ := norm_pos_iff.2 hcM
  refine ⟨a.coeff I, hc0, le_antisymm ?_ ?_⟩
  · refine norm_aeval_le_of_norm_coeff_le hs1 zero_le_one _ fun J => ?_
    rw [coeff_C_mul]
    push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    by_cases hJ : J ∈ a.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ]; push_cast; rw [norm_zero]; exact hpos.le
  · have := norm_coeff_le_norm_aeval hG (C (a.coeff I)⁻¹ * a) I
    rw [coeff_C_mul] at this
    push_cast at this
    rwa [inv_mul_cancel₀ hcM, norm_one] at this

include hG hs1 in
theorem inv_mem_unitDenominatorFractions {x : M} (hx : x ∈ unitDenominatorFractions K' s) : x⁻¹ ∈ unitDenominatorFractions K' s := by
  obtain ⟨a, h, hh, rfl⟩ := hx
  by_cases ha : aeval s a = 0
  · refine ⟨0, 1, by simp, ?_⟩; rw [ha, zero_div, inv_zero, map_zero, zero_div]
  obtain ⟨c, hc, hn⟩ := exists_norm_aeval_C_inv_mul_eq_one hG hs1 ha
  refine ⟨C c⁻¹ * h, C c⁻¹ * a, hn, ?_⟩
  have hcM : (c : M) ≠ 0 := by exact_mod_cast hc
  simp only [map_mul, MvPolynomial.aeval_C]
  have : (algebraMap K' M) c⁻¹ ≠ 0 := by
    rw [map_inv₀]; exact inv_ne_zero hcM
  rw [inv_div, mul_div_mul_left _ _ this]

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields

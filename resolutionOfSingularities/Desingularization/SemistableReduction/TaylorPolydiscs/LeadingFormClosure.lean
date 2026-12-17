import Desingularization.SemistableReduction.TaylorPolydiscs.AevalDifferenceBound
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

open MvPolynomial Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

theorem memClosurePolynomialsOfLeadingForms : MemClosurePolynomialsOfLeadingForms := by
  intro P E _ _ _ _ _ m y R hyy _hval hG hLF x hxR hxcl ε hε
  classical
  by_contra hcon
  have hfar : ∀ G : MvPolynomial (Fin m) P, ε ≤ ‖x - aeval y G‖ := fun G =>
    not_lt.1 fun h => hcon ⟨G, h⟩
  have hy : ∀ a, ‖y a‖ ≤ 1 := fun a => (hyy a).1
  have hyR : ∀ a, y a ∈ R := fun a => (hyy a).2
  obtain ⟨a, b, hb0, hab⟩ := exists_norm_sub_aeval_div_lt_of_mem_closure hxcl hε
  have hbne : b ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image b.support (fun I => ‖b.coeff I‖)
    (support_nonempty.2 hbne)
  have hc : b.coeff K ≠ 0 := mem_support_iff.1 hK
  have hmax' : ∀ I, ‖b.coeff I‖ ≤ ‖b.coeff K‖ := fun I => by
    by_cases hI : I ∈ b.support
    · exact hmax I hI
    · rw [notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  set b' := C (b.coeff K)⁻¹ * b with hb'
  set a' := C (b.coeff K)⁻¹ * a with ha'
  have hb'c : ∀ J, ‖b'.coeff J‖ ≤ 1 := fun J => by
    rw [hb', coeff_C_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' J) (norm_nonneg _)
  have hb'K : ‖b'.coeff K‖ = 1 := by rw [hb', coeff_C_mul, inv_mul_cancel₀ hc, norm_one]
  have hNb' : ‖aeval y b'‖ = 1 := le_antisymm (norm_aeval_le_of_norm_coeff_le hy b' hb'c) (hb'K ▸ hG b' K)
  have hB'0 : aeval y b' ≠ 0 := fun h => by rw [h, norm_zero] at hNb'; exact zero_ne_one hNb'
  have hu : algebraMap P E (b.coeff K)⁻¹ ≠ 0 := by simpa using hc
  have hfr : aeval y a' / aeval y b' = aeval y a / aeval y b := by
    rw [ha', hb', map_mul, map_mul, aeval_C, mul_div_mul_left _ _ hu]
  have hx : ‖x * aeval y b' - aeval y a'‖ < ε := by
    have : x * aeval y b' - aeval y a' = (x - aeval y a' / aeval y b') * aeval y b' := by
      field_simp
    rw [this, norm_mul, hNb', mul_one, hfr]; exact hab
  exact false_of_norm_mul_aeval_sub_aeval_lt hy hyR hG hLF hxR hε hfar a' b' hb'c K hb'K hx

end Desingularization.SemistableReduction.UniversalPolydiscs

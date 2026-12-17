import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.ApproximateDivision
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

open MvPolynomial

theorem false_of_norm_mul_aeval_sub_aeval_lt {P E : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E]
    [IsUltrametricDist E] [NormedAlgebra P E] {m : ℕ} {y : Fin m → E} {R : Subalgebra P E}
    (hy : ∀ a, ‖y a‖ ≤ 1) (hyR : ∀ a, y a ∈ R)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖aeval y G‖)
    (hLF : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - aeval y G‖ < ‖x‖)
    {x : E} (hxR : x ∈ R) {ε : ℝ} (hε : 0 < ε) (hfar : ∀ G : MvPolynomial (Fin m) P, ε ≤ ‖x - aeval y G‖)
    (a b : MvPolynomial (Fin m) P) (hb : ∀ J, ‖b.coeff J‖ ≤ 1) (K : Fin m →₀ ℕ)
    (hK : ‖b.coeff K‖ = 1) (hx : ‖x * aeval y b - aeval y a‖ < ε) : False := by
  classical
  let mo : MonomialOrder (Fin m) := MonomialOrder.lex
  let b₁ : MvPolynomial (Fin m) P :=
    ∑ J ∈ b.support.filter (fun J => ‖b.coeff J‖ = 1), monomial J (b.coeff J)
  have hc1 : ∀ I, b₁.coeff I = if ‖b.coeff I‖ = 1 then b.coeff I else 0 := by
    intro I
    simp only [b₁, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h : ‖b.coeff I‖ = 1
    · have : b.coeff I ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
      simp [Finset.mem_filter, h, this]
    · simp [Finset.mem_filter, h]
  let b₂ : MvPolynomial (Fin m) P := b - b₁
  have hbb : b = b₁ + b₂ := by simp [b₂]
  have hb₂ : ∀ I, ‖b₂.coeff I‖ < 1 := fun I => by
    simp only [b₂, AddMonoidAlgebra.coeff_sub_apply, hc1]
    split_ifs with h
    · simp
    · simpa using lt_of_le_of_ne (hb I) h
  have hε₀ : ‖aeval y b₂‖ < 1 := norm_aeval_lt_of_norm_coeff_lt hy b₂ hb₂
  have hb₁ : ∀ J, ‖b₁.coeff J‖ ≤ 1 := fun J => by
    rw [hc1]; split_ifs
    · exact hb J
    · simp
  have hb₁0 : b₁ ≠ 0 := fun h => by
    have := hc1 K
    rw [h, MvPolynomial.coeff_zero_apply, if_pos hK] at this
    rw [← this, norm_zero] at hK; exact zero_ne_one hK
  have hμb : ‖b.coeff (mo.degree b₁)‖ = 1 := by
    by_contra h
    apply mo.coeff_degree_ne_zero_iff.2 hb₁0
    rw [hc1, if_neg h]
  have hl : ‖mo.leadingCoeff b₁‖ = 1 := by
    show ‖b₁.coeff (mo.degree b₁)‖ = 1
    rw [hc1, if_pos hμb]; exact hμb
  have hμmax : ∀ J, ‖b.coeff J‖ = 1 → mo.toSyn J ≤ mo.toSyn (mo.degree b₁) := fun J hJ =>
    mo.le_degree (mem_support_iff.2 (by
      rw [hc1, if_pos hJ]; intro h0; rw [h0, norm_zero] at hJ; exact zero_ne_one hJ))
  have hNb : ‖aeval y b‖ = 1 :=
    le_antisymm (norm_aeval_le_of_norm_coeff_le hy b hb) (hK ▸ hG b K)
  have hNa : 0 < ‖aeval y a‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hNa) hε₀
  obtain ⟨Q, Rr, e, hae, hRr, he⟩ := exists_eq_mul_add_remainder_add_error_norm_le mo hy hG hb₁ hl a n
  rw [← hbb] at hae
  have he' : ‖aeval y e‖ < ε := by
    calc ‖aeval y e‖ ≤ ‖aeval y b₂‖ ^ n * ‖aeval y a‖ := he
      _ ≤ ‖aeval y b₂‖ ^ n * (‖aeval y a‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (norm_nonneg _) _)
      _ < ε := (lt_div_iff₀ hNa).1 hn
  have hA : aeval y a = aeval y Q * aeval y b + aeval y Rr + aeval y e := by
    rw [hae]; simp only [map_add, map_mul]
  set X' := x - aeval y Q with hX'
  have hρ : ε ≤ ‖X'‖ := hfar Q
  have hρ0 : 0 < ‖X'‖ := hε.trans_le hρ
  have key1 : ‖X' * aeval y b - aeval y Rr‖ < ε := by
    have : X' * aeval y b - aeval y Rr = (x * aeval y b - aeval y a) + aeval y e := by
      rw [hA, hX']; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx he')
  have hX'R : X' ∈ R := sub_mem hxR (aeval_mem_of_forall_mem hyR Q)
  have hX'0 : X' ≠ 0 := fun h => by rw [h, norm_zero] at hρ0; exact lt_irrefl _ hρ0
  obtain ⟨G, hGx⟩ := hLF X' hX'R hX'0
  have hNG : ‖aeval y G‖ = ‖X'‖ := norm_eq_of_norm_sub_lt hGx
  have key2 : ‖aeval y (Rr - G * b)‖ < ‖X'‖ := by
    have : aeval y (Rr - G * b) = -(X' * aeval y b - aeval y Rr) + (X' - aeval y G) * aeval y b := by
      simp only [map_sub, map_mul]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_neg]; exact key1.trans_le hρ
    · rw [norm_mul, hNb, mul_one]; exact hGx
  have hGe : ∃ I, ‖G.coeff I‖ = ‖X'‖ := by
    obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G
    exact ⟨I, le_antisymm (hNG ▸ hG G I) (hNG ▸ hI)⟩
  obtain ⟨K', hK'μ, hK'⟩ := exists_le_norm_coeff_mul_eq mo hb hμb hμmax hρ0 (fun I => hNG ▸ hG G I) hGe
  have hR0 : Rr.coeff K' = 0 := notMem_support_iff.1 (fun h => hRr K' h hK'μ)
  have : ‖(Rr - G * b).coeff K'‖ = ‖X'‖ := by rw [AddMonoidAlgebra.coeff_sub_apply, hR0, zero_sub, norm_neg, hK']
  exact lt_irrefl _ ((this.symm.trans_le (hG _ K')).trans_lt key2)

end Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

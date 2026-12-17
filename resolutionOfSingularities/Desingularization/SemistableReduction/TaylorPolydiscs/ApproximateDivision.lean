import Desingularization.SemistableReduction.TaylorPolydiscs.NormedDivision
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

open MvPolynomial

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

theorem exists_eq_mul_add_remainder_add_error_norm_le {E : Type u} [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E] {y : Fin m → E}
    (mo : MonomialOrder (Fin m)) (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖aeval y G‖)
    {b₁ b₂ : MvPolynomial (Fin m) P} (hb : ∀ J, ‖b₁.coeff J‖ ≤ 1) (hl : ‖mo.leadingCoeff b₁‖ = 1)
    (a : MvPolynomial (Fin m) P) (n : ℕ) :
    ∃ Q Rr e : MvPolynomial (Fin m) P, a = Q * (b₁ + b₂) + Rr + e ∧
      (∀ c ∈ Rr.support, ¬ mo.degree b₁ ≤ c) ∧ ‖aeval y e‖ ≤ ‖aeval y b₂‖ ^ n * ‖aeval y a‖ := by
  classical
  induction n with
  | zero => exact ⟨0, 0, a, by ring, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Q, Rr, e, h1, h2, h3⟩ := ih
    obtain ⟨q, r, hqr, hr, hq⟩ := exists_eq_mul_add_remainder_norm_quotient_le mo hb hl e
    have hqn : ‖aeval y q‖ ≤ ‖aeval y e‖ := by
      obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy q
      obtain ⟨J, hJ⟩ := hq I
      exact hI.trans (hJ.trans (hG e J))
    refine ⟨Q + q, Rr + r, -(q * b₂), ?_, ?_, ?_⟩
    · rw [h1, hqr]; ring
    · intro c hc
      rcases Finset.mem_union.1 (support_add hc) with h | h
      · exact h2 c h
      · exact hr c h
    · rw [map_neg, norm_neg, map_mul, norm_mul, pow_succ]
      calc ‖aeval y q‖ * ‖aeval y b₂‖ ≤ ‖aeval y e‖ * ‖aeval y b₂‖ :=
            mul_le_mul_of_nonneg_right hqn (norm_nonneg _)
        _ ≤ (‖aeval y b₂‖ ^ n * ‖aeval y a‖) * ‖aeval y b₂‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = _ := by ring

theorem exists_le_norm_coeff_mul_eq (mo : MonomialOrder (Fin m)) {b G : MvPolynomial (Fin m) P} {μ : Fin m →₀ ℕ} {ρ : ℝ}
    (hb : ∀ J, ‖b.coeff J‖ ≤ 1) (hμ : ‖b.coeff μ‖ = 1)
    (hμmax : ∀ J, ‖b.coeff J‖ = 1 → mo.toSyn J ≤ mo.toSyn μ)
    (hρ : 0 < ρ) (hG : ∀ I, ‖G.coeff I‖ ≤ ρ) (hGe : ∃ I, ‖G.coeff I‖ = ρ) :
    ∃ K, μ ≤ K ∧ ‖(G * b).coeff K‖ = ρ := by
  classical
  set S := G.support.filter (fun I => ‖G.coeff I‖ = ρ) with hS
  have hSne : S.Nonempty := by
    obtain ⟨I, hI⟩ := hGe
    refine ⟨I, Finset.mem_filter.2 ⟨mem_support_iff.2 fun h => ?_, hI⟩⟩
    rw [h, norm_zero] at hI; exact hρ.ne hI
  obtain ⟨ν, hνS, hνmax⟩ := Finset.exists_max_image S mo.toSyn hSne
  have hν : ‖G.coeff ν‖ = ρ := (Finset.mem_filter.1 hνS).2
  refine ⟨ν + μ, le_add_self, ?_⟩
  have hlt : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ),
      ‖G.coeff x.1 * b.coeff x.2‖ < ρ := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul]
    by_cases hJ : ‖b.coeff x.2‖ = 1
    · rw [hJ, mul_one]
      have hJμ : x.2 ≠ μ := by
        intro h; apply hne
        have : x.1 = ν := by rw [h] at hx; exact add_right_cancel hx
        exact Prod.ext this h
      have hlt2 : mo.toSyn x.2 < mo.toSyn μ :=
        lt_of_le_of_ne (hμmax _ hJ) (fun h => hJμ (mo.toSyn.injective h))
      have hlt1 : mo.toSyn ν < mo.toSyn x.1 := by
        by_contra h; rw [not_lt] at h
        have := add_lt_add_of_le_of_lt h hlt2
        rw [← map_add, ← map_add, hx] at this
        exact lt_irrefl _ this
      refine lt_of_le_of_ne (hG _) fun h => ?_
      have hmem : x.1 ∈ S := Finset.mem_filter.2
        ⟨mem_support_iff.2 fun h0 => by rw [h0, norm_zero] at h; exact hρ.ne h, h⟩
      exact absurd (hνmax _ hmem) (not_le.2 hlt1)
    · have h1 : ‖b.coeff x.2‖ < 1 := lt_of_le_of_ne (hb _) hJ
      calc ‖G.coeff x.1‖ * ‖b.coeff x.2‖ ≤ ρ * ‖b.coeff x.2‖ :=
            mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)
        _ < ρ := mul_lt_of_lt_one_right hρ h1
  have hmem : (ν, μ) ∈ Finset.HasAntidiagonal.antidiagonal (ν + μ) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ),
      G.coeff x.1 * b.coeff x.2‖ < ρ := by
    by_cases hne : ((Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ)).Nonempty
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun x => G.coeff x.1 * b.coeff x.2)
      exact hle.trans_lt (hlt i hi)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; exact hρ
  have h0 : ‖G.coeff (ν, μ).1 * b.coeff (ν, μ).2‖ = ρ := by simp [norm_mul, hν, hμ]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hrest.ne'), h0,
    max_eq_left hrest.le]

end Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

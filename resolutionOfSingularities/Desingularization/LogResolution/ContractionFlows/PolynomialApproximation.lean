import Desingularization.LogResolution.ContractionFlows.SeriesRescaling
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_polynomial_close_of_norm_coeff_le_one {g : PowerSeries P} (hg0 : PowerSeries.constantCoeff g = 0) (hg : CoeffTendstoZero g)
    (hg1 : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1) (hge : ∃ n, ‖PowerSeries.coeff n g‖ = 1)
    {π0 : P} (hπ0 : ‖π0‖ = 1 / 2) :
    ∃ (F : Polynomial P) (e' : ℕ), F.natDegree = e' + 1 ∧ ‖F.leadingCoeff‖ = 1 ∧
      (∀ j, ‖F.coeff j‖ ≤ 1) ∧ F.coeff 0 = 0 ∧ derivative F ≠ 0 ∧
      ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ n, ‖PowerSeries.coeff n ((F : PowerSeries P) - g)‖ ≤ ϑ := by
  classical
  set A := (finite_setOf_le_norm_coeff_of_coeffTendstoZero hg one_pos).toFinset with hA
  obtain ⟨n1, hn1⟩ := hge
  have hn1A : n1 ∈ A := by simp [hA, hn1]
  set e := A.max' ⟨n1, hn1A⟩ with hedef
  have heA : e ∈ A := A.max'_mem _
  have hge1 : ‖PowerSeries.coeff e g‖ = 1 := le_antisymm (hg1 e) (by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heA; exact heA)
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, norm_zero] at hge1; norm_num at hge1
    · exact h
  have hgt : ∀ n, e < n → ‖PowerSeries.coeff n g‖ < 1 := fun n hn => by
    by_contra h
    have : n ∈ A := by simp [hA]; linarith
    exact absurd (A.le_max' n this) (not_le.2 hn)
  set T := ((finite_setOf_le_norm_coeff_of_coeffTendstoZero hg (show (0 : ℝ) < 1 / 2 by norm_num)).toFinset).filter (e < ·) with hT
  obtain ⟨M1, hM1, hM1T⟩ := exists_lt_forall_le_of_forall_lt T (fun n => ‖PowerSeries.coeff n g‖) 1 fun n hn =>
    hgt n (Finset.mem_filter.1 hn).2
  set ϑ := max M1 (1 / 2) with hϑ
  have hϑ1 : ϑ < 1 := max_lt hM1 (by norm_num)
  have htail : ∀ n, e < n → ‖PowerSeries.coeff n g‖ ≤ ϑ := fun n hn => by
    by_cases h : 1 / 2 ≤ ‖PowerSeries.coeff n g‖
    · exact (hM1T n (Finset.mem_filter.2 ⟨by simpa using h, hn⟩)).trans (le_max_left _ _)
    · exact (not_le.1 h).le.trans (le_max_right _ _)
  set π' : P := if PowerSeries.coeff 1 g + π0 = 0 then π0 ^ 2 else π0 with hπ'
  have hπ'n : ‖π'‖ ≤ 1 / 2 := by
    rw [hπ']; split_ifs
    · rw [norm_pow, hπ0]; norm_num
    · rw [hπ0]
  have hπ'ne : PowerSeries.coeff 1 g + π' ≠ 0 := by
    rw [hπ']; split_ifs with h
    · intro h2
      have : π0 ^ 2 - π0 = 0 := by linear_combination h2 - h
      have hπ0ne : π0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hπ0; norm_num at hπ0
      have hπ01 : π0 ≠ 1 := by intro h1; rw [h1, norm_one] at hπ0; norm_num at hπ0
      have : π0 * (π0 - 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hπ0ne h3
      · exact hπ01 (sub_eq_zero.1 h3)
    · exact h
  set F : Polynomial P := PowerSeries.trunc (e + 1) g + Polynomial.C π' * Polynomial.X with hF
  have hFc : ∀ j, F.coeff j = (if j < e + 1 then PowerSeries.coeff j g else 0) + if j = 1 then π' else 0 :=
    fun j => by rw [hF, coeff_add, PowerSeries.coeff_trunc, coeff_C_mul_X]
  have hnorm_add : ∀ j, ‖(if j < e + 1 then PowerSeries.coeff j g else 0) + if j = 1 then π' else 0‖ ≤ 1 :=
    fun j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by
      split_ifs
      · exact hg1 j
      · simp) (by
      split_ifs
      · linarith
      · simp))
  have hFe : ‖F.coeff e‖ = 1 := by
    rw [hFc, if_pos (Nat.lt_succ_self e)]
    have hlt : ‖(if e = 1 then π' else 0)‖ < ‖PowerSeries.coeff e g‖ := by
      rw [hge1]; split_ifs
      · linarith
      · simp
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le, hge1]
  have hdeg : F.natDegree = e := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
      have hn' : e < n := by exact_mod_cast hn
      rw [hFc, if_neg (by omega), if_neg (by omega), add_zero]
    · intro h; rw [h, norm_zero] at hFe; norm_num at hFe
  refine ⟨F, e - 1, by omega, by rw [leadingCoeff, hdeg, hFe], fun j => by rw [hFc]; exact hnorm_add j,
    by rw [hFc, if_pos (by omega), if_neg (by omega), add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0],
    fun h => ?_, ϑ, by positivity, hϑ1, fun n => ?_⟩
  · have h0 : (derivative F).coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
    simp only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] at h0
    rw [hFc, if_pos (by omega), if_pos rfl] at h0
    exact hπ'ne h0
  · rw [map_sub, Polynomial.coeff_coe, hFc]
    split_ifs with h1 h2
    · rw [add_sub_cancel_left]; exact hπ'n.trans (le_max_right _ _)
    · rw [add_zero, sub_self, norm_zero]; positivity
    · omega
    · rw [zero_add, zero_sub, norm_neg]; exact htail n (by omega)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

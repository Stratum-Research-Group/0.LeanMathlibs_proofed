import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussCoeffValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_eq_C_mul_add_of_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) (π₀ : O)
    (h' G : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (hh' : IsRestricted V h')
    (hG : IsRestricted V G)
    (a₁ : O) (ha₁ : a₁ ≠ 0) (hπa : V.v π₀ ≤ V.v a₁)
    (hb : ∀ β ψ, IsOpenUnitBallPoint V β ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (ψ G) ≤ V.v a₁) :
    ∃ G₁ K : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V G₁ ∧ IsRestricted V K ∧
      G = MvPowerSeries.C (WittVector.teichmuller p a₁) * G₁ + distinguishedPowerSeries π₀ h' * K := by
  have := UntiltDomain.isDomain V
  have hdvd : ∀ I, a₁ ∣ (MvPowerSeries.coeff I G).coeff 0 := fun I =>
    V.dvd_of_le _ _ (v_coeff_coeff_zero_le_of_untiltNorm_le V hN hE hU hD hP π₀ h' G hπ a₁ ha₁ hπa hb I)
  choose q hq using hdvd
  have hy : ∀ I, ∃ y : WittVector p O, y * (p : WittVector p O) =
      MvPowerSeries.coeff I G
        - WittVector.teichmuller p ((MvPowerSeries.coeff I G).coeff 0) := by
    intro I
    refine Ideal.mem_span_singleton'.1 ?_
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  choose y hy using hy
  obtain ⟨t₀, ht₀⟩ := V.dvd_of_le _ _ hπa
  let Q : MvPowerSeries (Fin n) (WittVector p O) := fun I => WittVector.teichmuller p (q I)
  let Y : MvPowerSeries (Fin n) (WittVector p O) := fun I => y I
  have hGQY : G = MvPowerSeries.C (WittVector.teichmuller p a₁) * Q
      + MvPowerSeries.C (p : WittVector p O) * Y := by
    refine MvPowerSeries.ext fun I => ?_
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
    show _ = WittVector.teichmuller p a₁ * WittVector.teichmuller p (q I)
      + (p : WittVector p O) * y I
    rw [← map_mul, ← hq I]
    linear_combination (hy I).symm
  have hJle : ∀ ϖ : O,
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (a₁ * ϖ)} :
        Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} :
        Set (WittVector p O)) := by
    intro ϖ
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hsmall : ∀ ϖ : O, ϖ ≠ 0 → V.v ϖ < 1 → a₁ * ϖ ≠ 0 ∧ V.v (a₁ * ϖ) < 1 := fun ϖ h0 h1 =>
    ⟨mul_ne_zero ha₁ h0, by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one a₁)) h1⟩
  have hQ : IsRestricted V Q := by
    intro ϖ h0 h1 m
    obtain ⟨h0', h1'⟩ := hsmall ϖ h0 h1
    refine (hG _ h0' h1' m).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    intro hc; apply hI
    show WittVector.teichmuller p (q I) ∈ _
    apply teichmuller_mem_span_pow_of_pow_dvd
    rcases m with _ | k
    · simp
    · have h1 := pow_dvd_coeff_zero_of_mem_span_pow (a₁ * ϖ) (k + 1) _ hc
      rw [hq I] at h1
      have h2 : a₁ * ϖ ^ (k + 1) ∣ (a₁ * ϖ) ^ (k + 1) := ⟨a₁ ^ k, by ring⟩
      exact (mul_dvd_mul_iff_left ha₁).1 (h2.trans h1)
  have hY : IsRestricted V Y := by
    intro ϖ h0 h1 m
    obtain ⟨h0', h1'⟩ := hsmall ϖ h0 h1
    refine (hG _ h0' h1' (m + 1)).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    intro hc; apply hI
    show y I ∈ _
    have hT := teichmuller_mem_span_pow_of_pow_dvd (p := p) (m + 1) (pow_dvd_coeff_zero_of_mem_span_pow (a₁ * ϖ) (m + 1) _ hc)
    have hpy : (p : WittVector p O) * y I ∈
        Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (a₁ * ϖ)} :
          Set (WittVector p O)) ^ (m + 1) := by
      rw [mul_comm (p : WittVector p O), hy I]; exact Ideal.sub_mem _ hc hT
    exact Ideal.pow_right_mono (hJle ϖ) m (mem_span_pow_of_natCast_mul_mem_pow_succ V (a₁ * ϖ) h0' m (y I) hpy)
  refine ⟨Q + MvPowerSeries.C (WittVector.teichmuller p t₀) * h' * Y, Y,
    isRestricted_add V hQ (isRestricted_mul V (isRestricted_C_mul V _ hh') hY), hY, ?_⟩
  have hπ₀ : MvPowerSeries.C (WittVector.teichmuller p π₀) =
      (MvPowerSeries.C (WittVector.teichmuller p a₁)
        * MvPowerSeries.C (WittVector.teichmuller p t₀) :
        MvPowerSeries (Fin n) (WittVector p O)) := by
    rw [ht₀, map_mul, map_mul]
  simp only [distinguishedPowerSeries, ← MvPowerSeries.c_eq_algebraMap]
  linear_combination hGQY + h' * Y * hπ₀

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

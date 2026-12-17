import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussSpanPow
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isRestricted_add (V : PerfectCompleteValuation p O) {n : ℕ} {G H : MvPowerSeries (Fin n) (WittVector p O)}
    (hG : IsRestricted V G) (hH : IsRestricted V H) : IsRestricted V (G + H) := by
  intro ϖ h0 h1 m
  refine ((hG ϖ h0 h1 m).union (hH ϖ h0 h1 m)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hI (by rw [map_add]; exact Ideal.add_mem _ hc.1 hc.2)

theorem isRestricted_C_mul (V : PerfectCompleteValuation p O) {n : ℕ} (c : WittVector p O)
    {G : MvPowerSeries (Fin n) (WittVector p O)}
    (hG : IsRestricted V G) : IsRestricted V (MvPowerSeries.C c * G) := by
  intro ϖ h0 h1 m
  refine (hG ϖ h0 h1 m).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  intro hc
  exact hI (by rw [MvPowerSeries.coeff_C_mul]; exact Ideal.mul_mem_left _ _ hc)

theorem isRestricted_mul (V : PerfectCompleteValuation p O) {n : ℕ} {G H : MvPowerSeries (Fin n) (WittVector p O)}
    (hG : IsRestricted V G) (hH : IsRestricted V H) : IsRestricted V (G * H) := by
  classical
  intro ϖ h0 h1 m
  refine ((hG ϖ h0 h1 m).image2 (· + ·) (hH ϖ h0 h1 m)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI
  by_contra hc
  apply hI
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  by_cases h1' : MvPowerSeries.coeff q.1 G ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m
  · exact Ideal.mul_mem_right _ _ h1'
  · by_cases h2' : MvPowerSeries.coeff q.2 H ∈
        Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m
    · exact Ideal.mul_mem_left _ _ h2'
    · exact absurd ⟨q.1, h1', q.2, h2', hq⟩ hc

theorem isRestricted_zero (V : PerfectCompleteValuation p O) {n : ℕ} :
    IsRestricted V (0 : MvPowerSeries (Fin n) (WittVector p O)) := by
  intro ϖ h0 h1 m
  refine Set.finite_empty.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_zero] at hI
  exact absurd (Ideal.zero_mem _) hI

theorem isRestricted_rescaleByTeichmuller (V : PerfectCompleteValuation p O) {n : ℕ} (ρ : O) (hρ : V.v ρ < 1)
    (G : MvPowerSeries (Fin n) (WittVector p O)) : IsRestricted V (rescaleByTeichmuller ρ G) := by
  intro ϖ h0 h1 m
  have hpos : 0 < V.v ϖ ^ m :=
    pow_pos (by rw [pos_iff_ne_zero]; exact fun h => h0 (V.eq_zero _ h)) m
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hpos hρ
  refine (finite_setOf_totalDegree_lt n N).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hc
  push Not at hc
  apply hI
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  rw [coeff_rescaleByTeichmuller, hk, pow_add]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
  rw [← map_pow]
  apply teichmuller_mem_span_pow_of_pow_dvd
  exact V.dvd_of_le _ _ (by rw [map_pow, map_pow]; exact hN.le)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

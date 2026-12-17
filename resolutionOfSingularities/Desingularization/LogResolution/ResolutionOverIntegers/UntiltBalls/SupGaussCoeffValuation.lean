import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ZerothWittCoeff
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_coeff_coeff_zero_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) (π₀ : O)
    (h' G : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (a₁ : O) (ha₁ : a₁ ≠ 0)
    (hπa : V.v π₀ ≤ V.v a₁)
    (hb : ∀ β ψ, IsOpenUnitBallPoint V β ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (ψ G) ≤ V.v a₁)
    (I : Fin n →₀ ℕ) : V.v ((MvPowerSeries.coeff I G).coeff 0) ≤ V.v a₁ := by
  refine NNReal.le_of_forall_lt_one_mul_le fun s hs => ?_
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  obtain ⟨t, ht0, ht1, hts⟩ : ∃ t : ℝ≥0, 0 < t ∧ t < 1 ∧ s ≤ t ^ totalDegree I := by
    by_cases hk : totalDegree I = 0
    · exact ⟨s, pos_iff_ne_zero.2 hs0, hs, by rw [hk, pow_zero]; exact hs.le⟩
    · refine ⟨s ^ ((totalDegree I : ℝ)⁻¹), NNReal.rpow_pos (pos_iff_ne_zero.2 hs0),
        NNReal.rpow_lt_one hs (by positivity), ?_⟩
      rw [NNReal.rpow_inv_natCast_pow _ hk]
  obtain ⟨ρ', hρ'⟩ := V.exists_val t ht0 ht1.le
  obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_between ht1
  obtain ⟨τ, hτ⟩ := V.exists_val r₂ (ht0.trans hr₂a) hr₂b.le
  have ha₁pos : 0 < V.v a₁ := by
    rw [pos_iff_ne_zero]; exact fun h0 => ha₁ (V.eq_zero _ h0)
  have hτ1 : V.v τ < 1 := hτ ▸ hr₂b
  obtain ⟨N, hN'⟩ := NNReal.exists_pow_lt_of_lt_one ha₁pos hτ1
  have hIb : I ≤ boxIndex n (totalDegree I + N) := by
    rw [le_boxIndex_iff]; exact fun i => (le_totalDegree I i).trans (Nat.le_add_right _ _)
  have hbound : ∀ ε : Fin n → O, (∀ i, V.v (ε i) ≤ V.v ρ') →
      V.v (MvPolynomial.eval ε (MvPowerSeries.trunc' O (boxIndex n (totalDegree I + N)) (zerothWittCoeff G))) ≤ V.v a₁ := by
    intro ε hε
    have hε1 : ∀ i, V.v (ε i) < 1 := fun i => (hε i).trans_lt (hρ' ▸ ht1)
    obtain ⟨ψ, hψ⟩ := hE ε hε1
    have hξ := SchwarzLemma.isDistinguished_apply_distinguishedPowerSeries V hD ψ π₀ h' hπ
    obtain ⟨hTm, hmul, hadd, -, -, hle1, hcong, -⟩ := hN _ hξ
    have hneg : ∀ y : WittVector p O,
        untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (-y) ≤ untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) y := fun y => by
      rw [show -y = (-1 : WittVector p O) * y by ring, hmul]
      exact mul_le_of_le_one_left zero_le (hle1 _)
    have hp : untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (p : WittVector p O) ≤ V.v π₀ := by
      rw [hcong (p : WittVector p O) (WittVector.teichmuller p π₀ * ψ h') (by
          rw [show (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h' = ψ (distinguishedPowerSeries π₀ h') from
            (SchwarzLemma.apply_distinguishedPowerSeries ψ π₀ h').symm]
          exact Ideal.mem_span_singleton_self _), hmul, hTm]
      exact mul_le_of_le_one_right zero_le (hle1 _)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (eval_trunc_sub_teichmuller_eval_mem_span ε (totalDegree I + N) G)
    have htail := untiltNorm_apply_le_pow_of_coeff_eq_zero_on_box V hN hE hU _ hξ ε ψ hψ τ
      (fun i => (hε i).trans_lt (by rw [hρ', hτ]; exact hr₂a)) (totalDegree I + N)
      (G - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (totalDegree I + N)) G :
        MvPowerSeries (Fin n) (WittVector p O)))
      (fun J hJ => by rw [coeff_sub_trunc, if_pos hJ])
    have heq : WittVector.teichmuller p
        (MvPolynomial.eval ε (MvPowerSeries.trunc' O (boxIndex n (totalDegree I + N)) (zerothWittCoeff G))) =
        ψ G + (-(ψ (G - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (totalDegree I + N)) G :
          MvPowerSeries (Fin n) (WittVector p O))))
          + -(w * (p : WittVector p O))) := by
      rw [map_sub, apply_coe_eq_eval_of_isOpenUnitBallPoint V hψ]; linear_combination hw
    rw [← hTm, heq]
    refine (hadd _ _).trans (max_le (hb ε ψ hψ) ((hadd _ _).trans (max_le ?_ ?_)))
    · refine (hneg _).trans (htail.trans ?_)
      exact (pow_le_pow_of_le_one zero_le (V.le_one τ) (by omega : N ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison.totalDegree I + N + 1)).trans hN'.le
    · refine (hneg _).trans ?_
      rw [hmul]
      exact (mul_le_of_le_one_left zero_le (hle1 _)).trans (hp.trans hπa)
  have key := hP _ a₁ ρ' hbound I
  rw [MvPowerSeries.coeff_trunc', if_pos hIb, coeff_zerothWittCoeff, hρ'] at key
  calc s * V.v ((MvPowerSeries.coeff I G).coeff 0)
      ≤ t ^ totalDegree I * V.v ((MvPowerSeries.coeff I G).coeff 0) := mul_le_mul_left hts _
    _ = V.v ((MvPowerSeries.coeff I G).coeff 0) * t ^ (I.sum fun _ k => k) := mul_comm _ _
    _ ≤ V.v a₁ := key

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

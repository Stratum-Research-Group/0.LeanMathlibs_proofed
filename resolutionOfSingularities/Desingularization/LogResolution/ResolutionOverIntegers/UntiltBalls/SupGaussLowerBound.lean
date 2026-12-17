import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_eq_C_mul_add_of_pow_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) (π₀ : O)
    (h' : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (hh' : IsRestricted V h') :
    ∀ (l : ℕ) (a : O) (G : MvPowerSeries (Fin n) (WittVector p O)), a ≠ 0 →
      V.v π₀ ^ l ≤ V.v a → IsRestricted V G →
      (∀ β ψ, IsOpenUnitBallPoint V β ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (ψ G) ≤ V.v a) →
      ∃ G₁ K : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V G₁ ∧ IsRestricted V K ∧
        G = MvPowerSeries.C (WittVector.teichmuller p a) * G₁ + distinguishedPowerSeries π₀ h' * K := by
  intro l
  induction l with
  | zero =>
    intro a G ha hl hG hb
    rw [pow_zero] at hl
    exact exists_eq_C_mul_add_of_le_of_untiltNorm_le V hN hE hU hD hP π₀ h' G hπ hh' hG a ha ((V.le_one π₀).trans hl) hb
  | succ l ih =>
    intro a G ha hl hG hb
    by_cases hπa : V.v π₀ ≤ V.v a
    · exact exists_eq_C_mul_add_of_le_of_untiltNorm_le V hN hE hU hD hP π₀ h' G hπ hh' hG a ha hπa hb
    push Not at hπa
    have hπpos : 0 < V.v π₀ := lt_of_le_of_lt zero_le hπa
    have hπ0 : π₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hπpos; exact lt_irrefl _ hπpos
    obtain ⟨a', ha'⟩ := V.dvd_of_le _ _ hπa.le
    have ha'0 : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
    have hl' : V.v π₀ ^ l ≤ V.v a' := by
      rw [ha', map_mul, pow_succ'] at hl
      exact le_of_mul_le_mul_left hl hπpos
    obtain ⟨G₁, K, hG₁, hK, hGe⟩ := exists_eq_C_mul_add_of_le_of_untiltNorm_le V hN hE hU hD hP π₀ h' G hπ hh' hG π₀ hπ0 le_rfl
      (fun β ψ hψ => (hb β ψ hψ).trans hπa.le)
    have hb₁ : ∀ β ψ, IsOpenUnitBallPoint V β ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h')) (ψ G₁) ≤ V.v a' := by
      intro β ψ hψ
      have hξ := SchwarzLemma.isDistinguished_apply_distinguishedPowerSeries V hD ψ π₀ h' hπ
      obtain ⟨hTm, hmul, -, -, -, -, hcong, -⟩ := hN _ hξ
      have h1 := hb β ψ hψ
      rw [hGe, map_add, map_mul, map_mul, SchwarzLemma.apply_C,
        hcong _ (WittVector.teichmuller p π₀ * ψ G₁) (by
          rw [add_sub_cancel_left]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)),
        hmul, hTm, ha', map_mul] at h1
      exact le_of_mul_le_mul_left h1 hπpos
    obtain ⟨G₂, K₂, hG₂, hK₂, hG₁e⟩ := ih a' G₁ ha'0 hl' hG₁ hb₁
    refine ⟨G₂, K + MvPowerSeries.C (WittVector.teichmuller p π₀) * K₂, hG₂,
      isRestricted_add V hK (isRestricted_C_mul V _ hK₂), ?_⟩
    rw [hGe, hG₁e, ha', map_mul, map_mul]; ring

theorem gaussNorm_le_of_eq_C_mul_add (V : PerfectCompleteValuation p O) {n : ℕ} (Φ' F g' k : MvPowerSeries (Fin n) (WittVector p O))
    (a : O)
    (hg : IsRestricted V g') (hk : IsRestricted V k)
    (he : F = MvPowerSeries.C (WittVector.teichmuller p a) * g' + Φ' * k) :
    gaussNorm V Φ' F ≤ V.v a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, ⟨g', k, hg, hk, by rw [he, MvPowerSeries.c_eq_algebraMap]⟩, rfl⟩

theorem gaussNorm_rescale_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) (π₀ ρ : O)
    (h f : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (hρ0 : ρ ≠ 0)
    (hρ1 : V.v ρ < 1) (s : ℝ≥0)
    (hs : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ s) :
    gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) ≤ s := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  by_cases hc1 : 1 ≤ c
  · refine (gaussNorm_le_of_eq_C_mul_add V _ (rescaleByTeichmuller ρ f) (rescaleByTeichmuller ρ f) 0 1 (isRestricted_rescaleByTeichmuller V ρ hρ1 f) (isRestricted_zero V)
      (by simp)).trans ?_
    rw [map_one]; exact hc1
  push Not at hc1
  have hcpos : 0 < c := lt_of_le_of_lt zero_le hc
  obtain ⟨a, ha⟩ := V.exists_val c hcpos hc1.le
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; exact hcpos.ne ha
  have hapos : 0 < V.v a := ha ▸ hcpos
  obtain ⟨l, hl⟩ := NNReal.exists_pow_lt_of_lt_one hapos hπ
  have hρpos : 0 < V.v ρ := by rw [pos_iff_ne_zero]; exact fun h0 => hρ0 (V.eq_zero _ h0)
  obtain ⟨G₁, K, hG₁, hK, he⟩ := exists_eq_C_mul_add_of_pow_le_of_untiltNorm_le V hN hE hU hD hP π₀ (rescaleByTeichmuller ρ h) hπ (isRestricted_rescaleByTeichmuller V ρ hρ1 h)
    l a (rescaleByTeichmuller ρ f) ha0 hl.le (isRestricted_rescaleByTeichmuller V ρ hρ1 f) (by
      intro β ψ hψ
      have hlt : ∀ i, V.v (ρ * β i) < V.v ρ := fun i => by
        rw [map_mul]; exact mul_lt_of_lt_one_right hρpos (hψ.1 i)
      have hball := SchwarzLemma.isOpenUnitBallPoint_compScale V ρ β ψ hψ (fun i => (hlt i).trans hρ1)
      have hrad : ballRadius V (fun i => ρ * β i) < V.v ρ := by
        rw [ballRadius, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (ne_of_gt hρpos))]
        exact fun i _ => hlt i
      have := hs _ _ hball hrad
      rw [SchwarzLemma.compScale_apply, SchwarzLemma.compScale_apply, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries] at this
      rw [ha]; exact this.trans hc.le)
  rw [← DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries] at he
  exact (gaussNorm_le_of_eq_C_mul_add V _ _ _ _ _ hG₁ hK he).trans ha.le

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

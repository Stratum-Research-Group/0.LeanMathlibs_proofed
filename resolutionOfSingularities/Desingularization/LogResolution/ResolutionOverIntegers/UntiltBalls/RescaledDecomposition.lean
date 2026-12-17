import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RescaleHomogenize
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem rescaleByTeichmuller_algebraMap {n : ℕ} (ρ : O) (c : WittVector p O) :
    rescaleByTeichmuller ρ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) c) =
      algebraMap (WittVector p O) _ c := by
  rw [← scaleAlgHom_apply, AlgHom.commutes]

theorem exists_rescaled_decomposition_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hR : WindowLemmaOpenBall V n) (π₀ ρ : O)
    (h f : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (hρ : ρ ≠ 0)
    (hρ1 : V.v ρ < 1) (a : O)
    (ha0 : a ≠ 0)
    (hbound : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a)
    (N : ℕ) (s : O) (hs : ρ ^ N = a * s) :
    ∃ (Gp Kp : MvPolynomial (Fin n) (WittVector p O)) (D : ℕ), (∀ I ∈ Gp.support, totalDegree I ≤ D) ∧
      (∀ I ∈ Kp.support, totalDegree I ≤ D) ∧
      algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ ^ D) * f =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
          (rescaleHomogenize ρ D Gp : MvPowerSeries (Fin n) (WittVector p O)) +
        algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ ^ D) *
          (f - restrictSupport {I | totalDegree I < N} f) +
        distinguishedPowerSeries π₀ h * (rescaleHomogenize ρ D Kp : MvPowerSeries (Fin n) (WittVector p O)) +
        algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) *
          (h - restrictSupport {I | totalDegree I < N} h) *
          (rescaleHomogenize ρ D Kp : MvPowerSeries (Fin n) (WittVector p O)) := by
  have hapos : 0 < V.v a := pos_iff_ne_zero.2 fun h0 => ha0 (V.eq_zero _ h0)
  have hmem := hR π₀ ρ h f a hπ ha0 hρ hbound
  obtain ⟨G0, K0, hGK⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨_, hPf, hf⟩ := rescaleByTeichmuller_eq_restrictSupport_add_tailDiv V N hρ1 hs f
  obtain ⟨_, hPh, hh⟩ := rescaleByTeichmuller_eq_restrictSupport_add_tailDiv V N hρ1 hs h
  set P := restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ f) with hPdef
  set H := restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ h) with hHdef
  set Tf := tailDiv ρ s N f
  set Th := tailDiv ρ s N h
  have hΦ : rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) =
      distinguishedPowerSeries π₀ H - algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * Th) := by
    rw [rescaleByTeichmuller_distinguishedPowerSeries, hh, distinguishedPowerSeries, distinguishedPowerSeries]
    ring
  obtain ⟨l, hl⟩ := NNReal.exists_pow_lt_of_lt_one hapos hπ
  obtain ⟨G, K, hG, hK, hPGK⟩ := exists_finiteSupport_combination_of_v_pow_le V H hPh l a ha0 hl.le P hPf
    (G0 - Tf - algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * Th * K0) K0
    (by linear_combination -hf - hGK + K0 * hΦ)
  have hb : rescaleByTeichmuller ρ f = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
      (G + Tf + algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * (Th * K)) +
      rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) * K := by
    linear_combination hf + hPGK - K * hΦ
  have hf' : rescaleByTeichmuller ρ (f - restrictSupport {I | totalDegree I < N} f) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * Tf := by
    rw [map_sub, ← restrictSupport_rescaleByTeichmuller]
    linear_combination hf + hPdef
  have hh' : rescaleByTeichmuller ρ (h - restrictSupport {I | totalDegree I < N} h) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * Th := by
    rw [map_sub, ← restrictSupport_rescaleByTeichmuller]
    linear_combination hh + hHdef
  obtain ⟨Gp, rfl⟩ := exists_mvPolynomial_coe_eq_of_hasFiniteSupport G hG
  obtain ⟨Kp, rfl⟩ := exists_mvPolynomial_coe_eq_of_hasFiniteSupport K hK
  set D := (Gp.support ∪ Kp.support).sup totalDegree
  have hDG : ∀ I ∈ Gp.support, totalDegree I ≤ D := fun I hI =>
    Finset.le_sup (f := totalDegree) (Finset.mem_union_left _ hI)
  have hDK : ∀ I ∈ Kp.support, totalDegree I ≤ D := fun I hI =>
    Finset.le_sup (f := totalDegree) (Finset.mem_union_right _ hI)
  refine ⟨Gp, Kp, D, hDG, hDK, ?_⟩
  apply rescaleByTeichmuller_injective V hρ
  simp only [map_add, map_mul, rescaleByTeichmuller_algebraMap]
  rw [rescaleByTeichmuller_rescaleHomogenize ρ D Gp hDG, rescaleByTeichmuller_rescaleHomogenize ρ D Kp hDK, hf', hh']
  linear_combination
    algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p ρ ^ D) * hb

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

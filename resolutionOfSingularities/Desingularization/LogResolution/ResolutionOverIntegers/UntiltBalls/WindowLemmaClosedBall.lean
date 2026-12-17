import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictSupportTail
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RestrictedPowerSeriesFiniteSupport

noncomputable def scaleAlgHom {n : ℕ} (ρ : O) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] MvPowerSeries (Fin n) (WittVector p O) :=
  MvPowerSeries.rescaleAlgHom (fun _ => WittVector.teichmuller p ρ)

theorem scaleAlgHom_apply {n : ℕ} (ρ : O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    scaleAlgHom ρ f = rescaleByTeichmuller ρ f := by
  simp [scaleAlgHom, rescaleByTeichmuller, MvPowerSeries.rescaleAlgHom_apply]

theorem rescaleByTeichmuller_distinguishedPowerSeries {n : ℕ} (ρ π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (rescaleByTeichmuller ρ h) := by
  rw [← scaleAlgHom_apply, ← scaleAlgHom_apply, distinguishedPowerSeries, distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes,
    AlgHom.commutes]

end RestrictedPowerSeriesFiniteSupport

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport in
theorem windowLemmaClosedBall_of_windowLemmaOpenBall (V : PerfectCompleteValuation p O) (n : ℕ) (hR : WindowLemmaOpenBall V n) : WindowLemmaClosedBall V n := by
  intro π₀ ρ h f a hπ ha hρ hρ1 hball
  have hmem := hR π₀ ρ h f a hπ ha hρ (fun ε ψ hψ hr => hball ε ψ hψ hr.le)
  obtain ⟨G0, K0, hGK⟩ := Ideal.mem_span_pair.1 hmem
  have hapos : 0 < V.v a := pos_iff_ne_zero.2 fun h0 => ha (V.eq_zero _ h0)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hapos hρ1
  obtain ⟨s, hs⟩ := V.dvd_of_le (ρ ^ N) a (by rw [map_pow]; exact hN.le)
  obtain ⟨hTf, hPf, hf⟩ := rescaleByTeichmuller_eq_restrictSupport_add_tailDiv V N hρ1 hs f
  obtain ⟨hTh, hPh, hh⟩ := rescaleByTeichmuller_eq_restrictSupport_add_tailDiv V N hρ1 hs h
  set P := restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ f)
  set H := restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ h)
  set Tf := tailDiv ρ s N f
  set Th := tailDiv ρ s N h
  have hΦ : rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) =
      distinguishedPowerSeries π₀ H - algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * Th) := by
    rw [rescaleByTeichmuller_distinguishedPowerSeries, hh, distinguishedPowerSeries, distinguishedPowerSeries]
    ring
  obtain ⟨l, hl⟩ := NNReal.exists_pow_lt_of_lt_one hapos hπ
  obtain ⟨G, K, hG, hK, hPGK⟩ := exists_finiteSupport_combination_of_v_pow_le V H hPh l a ha hl.le P hPf
    (G0 - Tf - algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * Th * K0) K0
    (by linear_combination -hf - hGK + K0 * hΦ)
  refine ⟨G + Tf + algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * (Th * K), K,
    isRestricted_add V (isRestricted_add V (isRestricted_of_hasFiniteSupport V hG) hTf) (isRestricted_algebraMap_mul V _ (isRestricted_mul_of_hasFiniteSupport V hTh hK)),
    isRestricted_of_hasFiniteSupport V hK, ?_⟩
  linear_combination hf + hPGK - K * hΦ

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

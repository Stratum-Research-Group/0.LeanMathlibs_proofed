import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace DistinguishedPowerSeriesRescaling

noncomputable def scaleAlgHom {n : ℕ} (ρ : O) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] MvPowerSeries (Fin n) (WittVector p O) :=
  MvPowerSeries.rescaleAlgHom (fun _ => WittVector.teichmuller p ρ)

theorem scaleAlgHom_apply {n : ℕ} (ρ : O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    scaleAlgHom ρ f = rescaleByTeichmuller ρ f := by
  simp [scaleAlgHom, rescaleByTeichmuller, MvPowerSeries.rescaleAlgHom_apply]

theorem rescaleByTeichmuller_X {n : ℕ} (ρ : O) (i : Fin n) :
    rescaleByTeichmuller (p := p) ρ (MvPowerSeries.X i) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * MvPowerSeries.X i := by
  ext m
  rw [rescaleByTeichmuller, MvPowerSeries.coeff_rescale, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with hm
  · subst hm
    simp [Finsupp.prod_single_index]
  · simp

theorem rescaleByTeichmuller_distinguishedPowerSeries {n : ℕ} (ρ π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (rescaleByTeichmuller ρ h) := by
  rw [← scaleAlgHom_apply, ← scaleAlgHom_apply, distinguishedPowerSeries, distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes,
    AlgHom.commutes]

end DistinguishedPowerSeriesRescaling

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling in
theorem windowLemmaOpenBall_of_windowLemmaUnitBall (V : PerfectCompleteValuation p O) (n : ℕ) (hW : WindowLemmaUnitBall V n) (_hE : ExistsBallPoint V n)
    (_hU : BallPointUnique V n) : WindowLemmaOpenBall V n := by
  intro π₀ ρ h f a hπ ha hρ hball
  rw [rescaleByTeichmuller_distinguishedPowerSeries]
  refine hW π₀ (rescaleByTeichmuller ρ h) (rescaleByTeichmuller ρ f) a hπ ha ?_
  intro ε ψ hψ
  have hρpos : 0 < V.v ρ := by
    rw [pos_iff_ne_zero]
    exact fun h0 => hρ (V.eq_zero ρ h0)
  have hlt : ∀ i, V.v (ρ * ε i) < V.v ρ := by
    intro i
    rw [map_mul]
    exact mul_lt_of_lt_one_right hρpos (hψ.1 i)
  have hχ : IsOpenUnitBallPoint V (fun i => ρ * ε i) (ψ.comp (scaleAlgHom ρ)) := by
    refine ⟨fun i => lt_of_lt_of_le (hlt i) (V.le_one ρ), fun i => ?_⟩
    rw [AlgHom.comp_apply, scaleAlgHom_apply, rescaleByTeichmuller_X, map_mul, AlgHom.commutes, hψ.2 i,
      Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  have hrad : ballRadius V (fun i => ρ * ε i) < V.v ρ := by
    rw [ballRadius, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (ne_of_gt hρpos))]
    exact fun i _ => hlt i
  have key := hball _ _ hχ hrad
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, scaleAlgHom_apply, scaleAlgHom_apply, rescaleByTeichmuller_distinguishedPowerSeries] at key

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

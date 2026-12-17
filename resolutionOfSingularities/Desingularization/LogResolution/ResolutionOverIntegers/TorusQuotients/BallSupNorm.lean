import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem teichmuller_mem_span_of_v_le {a c : O} (h : V.v a ≤ V.v c) :
    WittVector.teichmuller p a ∈ Ideal.span {WittVector.teichmuller p c} := by
  obtain ⟨u, rfl⟩ := V.dvd_of_le a c h
  exact Ideal.mem_span_singleton.2 ⟨WittVector.teichmuller p u, by rw [map_mul]⟩

theorem apply_sub_constantCoeff_mem_span_teichmuller {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : IsOpenUnitBallPoint V ε ψ)
    (c : O) (hc : ∀ i, V.v (ε i) ≤ V.v c) (g : MvPowerSeries (Fin n) (WittVector p O)) :
      ψ g - MvPowerSeries.constantCoeff g ∈ Ideal.span {WittVector.teichmuller p c} := by
  obtain ⟨q, hq⟩ := BallPointEvaluation.exists_eq_sum_X_pow_mul_of_coeff_eq_zero
    (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) 0 (fun m hm => by
      have : m = 0 := Finsupp.ext fun i => by simpa using hm i
      subst this
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.algebraMap_apply])
  have e1 : ψ (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) =
      ψ g - MvPowerSeries.constantCoeff g := by
    rw [map_sub, AlgHom.commutes]; rfl
  rw [← e1, hq, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, hψ.2 i, zero_add, pow_one]
  exact Ideal.mul_mem_right _ _ (teichmuller_mem_span_of_v_le V (hc i))

theorem apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero {n : ℕ}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : IsOpenUnitBallPoint V 0 ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) : ψ g = MvPowerSeries.constantCoeff g := by
  have := apply_sub_constantCoeff_mem_span_teichmuller V hψ 0 (fun i => by simp) g
  rw [WittVector.teichmuller_zero, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem sSup_mul_sSup_le {S₁ S₂ : Set ℝ} {s : ℝ} (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (b1 : ∀ x ∈ S₁, 0 ≤ x)
    (b2 : ∀ y ∈ S₂, 0 ≤ y) (hb2 : BddAbove S₂) (h : ∀ x ∈ S₁, ∀ y ∈ S₂, x * y ≤ s) :
    sSup S₁ * sSup S₂ ≤ s := by
  obtain ⟨x₀, hx₀⟩ := h1
  obtain ⟨y₀, hy₀⟩ := h2
  have hs : 0 ≤ s := le_trans (mul_nonneg (b1 x₀ hx₀) (b2 y₀ hy₀)) (h x₀ hx₀ y₀ hy₀)
  have hc0 : 0 ≤ sSup S₂ := le_trans (b2 y₀ hy₀) (le_csSup hb2 hy₀)
  have step : ∀ x ∈ S₁, x * sSup S₂ ≤ s := by
    intro x hx
    rcases (b1 x hx).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hs
    · have : sSup S₂ ≤ s / x := csSup_le ⟨y₀, hy₀⟩ fun y hy => by
        rw [le_div_iff₀ h0]; linarith [h x hx y hy, mul_comm x y]
      rw [le_div_iff₀ h0] at this; linarith [mul_comm x (sSup S₂)]
  rcases hc0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hs
  · have : sSup S₁ ≤ s / sSup S₂ := csSup_le ⟨x₀, hx₀⟩ fun x hx => by
      rw [le_div_iff₀ h0]; exact step x hx
    rwa [le_div_iff₀ h0] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm

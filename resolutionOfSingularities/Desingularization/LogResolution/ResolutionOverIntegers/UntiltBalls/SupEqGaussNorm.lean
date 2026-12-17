import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussLowerBound
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem supEqGaussNorm_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) : SupEqGaussNorm V n := by
  intro π₀ ρ h f hπ hρ0 hρ1
  have hub : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε ≤ V.v ρ →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) := by
    intro ε ψ hψ hr
    refine le_csInf ⟨_, ⟨1, ⟨rescaleByTeichmuller ρ f, 0, isRestricted_rescaleByTeichmuller V ρ hρ1 f, isRestricted_zero V, by simp⟩, rfl⟩⟩ ?_
    rintro _ ⟨a, ⟨g', k, hg, hk, he⟩, rfl⟩
    exact untiltNorm_le_of_rescale_eq_teichmuller_mul_add V hN hE hU hD π₀ ρ h f hπ hρ0 hρ1 a g' k hg hk he ε ψ hψ hr
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨⟨ε, ψ⟩, ⟨hψ, hr⟩, rfl⟩
    exact hub ε ψ hψ hr
  · intro s hs
    exact gaussNorm_rescale_le_of_untiltNorm_le V hN hE hU hD hP π₀ ρ h f hπ hρ0 hρ1 s
      (fun ε ψ hψ hr => hs ⟨(ε, ψ), ⟨hψ, hr.le⟩, rfl⟩)
  · rintro _ ⟨⟨ε, ψ⟩, ⟨hψ, hr⟩, rfl⟩
    exact hub ε ψ hψ hr.le
  · intro s hs
    exact gaussNorm_rescale_le_of_untiltNorm_le V hN hE hU hD hP π₀ ρ h f hπ hρ0 hρ1 s
      (fun ε ψ hψ hr => hs ⟨(ε, ψ), ⟨hψ, hr⟩, rfl⟩)

theorem supEqGaussNorm_of_untiltNormIsValuation_of_closedBall (V : PerfectCompleteValuation p O) (n : ℕ) (_hC : WindowLemmaClosedBall V n) (hN : UntiltNormIsValuation V)
    (hE : ExistsBallPoint V n) (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (hP : PolynomialGaussNormLeSup V n) :
    SupEqGaussNorm V n :=
  supEqGaussNorm_of_untiltNormIsValuation V n hN hE hU hD hP

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

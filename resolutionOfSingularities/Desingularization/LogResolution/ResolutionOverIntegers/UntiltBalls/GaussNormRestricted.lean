import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsRestricted (V : PerfectCompleteValuation p O) {n : ℕ} (g : MvPowerSeries (Fin n) (WittVector p O)) : Prop :=
  ∀ ϖ : O, ϖ ≠ 0 → V.v ϖ < 1 → ∀ m : ℕ,
    {I : Fin n →₀ ℕ | MvPowerSeries.coeff I g ∉
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m}.Finite

noncomputable def gaussNorm (V : PerfectCompleteValuation p O) {n : ℕ}
    (Φ' g : MvPowerSeries (Fin n) (WittVector p O)) : ℝ≥0 :=
  sInf ((fun a => V.v a) '' {a : O | ∃ g' k : MvPowerSeries (Fin n) (WittVector p O),
    IsRestricted V g' ∧ IsRestricted V k ∧
    g = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g' + Φ' * k})

def WindowLemmaClosedBall (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (a : O), V.v π₀ < 1 → a ≠ 0 →
    ρ ≠ 0 → V.v ρ < 1 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε ≤ V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) →
    ∃ g k : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V g ∧ IsRestricted V k ∧
      rescaleByTeichmuller ρ f = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g +
        rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) * k

def SupEqGaussNorm (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 → ρ ≠ 0 →
    V.v ρ < 1 →
    IsLUB ((fun εψ : (Fin n → O) ×
          (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) =>
        untiltNorm V (εψ.2 (distinguishedPowerSeries π₀ h)) (εψ.2 f)) ''
        {εψ | IsOpenUnitBallPoint V εψ.1 εψ.2 ∧ ballRadius V εψ.1 ≤ V.v ρ})
      (gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f)) ∧
    IsLUB ((fun εψ : (Fin n → O) ×
          (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) =>
        untiltNorm V (εψ.2 (distinguishedPowerSeries π₀ h)) (εψ.2 f)) ''
        {εψ | IsOpenUnitBallPoint V εψ.1 εψ.2 ∧ ballRadius V εψ.1 < V.v ρ})
      (gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f))

def GaussNormMultiplicative (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h g₁ g₂ : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 → ρ ≠ 0 →
    V.v ρ < 1 →
    IsRestricted V g₁ → IsRestricted V g₂ →
    gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (g₁ * g₂) =
      gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) g₁ * gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) g₂

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

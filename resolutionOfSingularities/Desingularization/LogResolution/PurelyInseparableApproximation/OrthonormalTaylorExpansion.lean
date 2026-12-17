import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def OrthonormalTaylorExpansion : Prop :=
  ∀ (E Q : Type u) [NormedField E] [NormedField Q] [IsUltrametricDist E] [IsUltrametricDist Q]
    (σ : Type) [Fintype σ] (m : ℕ) (a : Fin m → MvPowerSeries σ E)
    (ξ : {f : MvPowerSeries σ E // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q),
    (∀ f g h, h.1 = f.1 + g.1 → ξ h = ξ f + ξ g) → (∀ f g h, h.1 = f.1 * g.1 → ξ h = ξ f * ξ g) →
    (∀ f, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) → (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ 1) →
    (∀ (c : Fin m → E) i, ‖c i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • a i')) →
    ∀ b : Fin m → (σ →₀ ℕ) → {f : MvPowerSeries σ E // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}, (∀ i I, (b i I).1 = hasseDeriv I (a i)) →
      ∀ (c : Fin m → Q) i (ε : ℝ), 0 < ε → ∃ I, ‖c i‖ ≤ ‖∑ i', c i' * ξ (b i' I)‖ + ε

end Desingularization.LogResolution.DeckTransformations

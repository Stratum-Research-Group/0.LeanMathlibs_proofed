import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def taylorIso : Prop :=
  ∀ (E Q : Type u) [NormedField E] [NormedField Q] [IsUltrametricDist E] [IsUltrametricDist Q]
    (σ : Type) [Fintype σ] (m : ℕ) (a : Fin m → MvPowerSeries σ E)
    (ξ : {f : MvPowerSeries σ E // IsBounded f} → Q),
    (∀ f g h, h.1 = f.1 + g.1 → ξ h = ξ f + ξ g) → (∀ f g h, h.1 = f.1 * g.1 → ξ h = ξ f * ξ g) →
    (∀ f, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1) → (∀ i, IsBounded (a i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (a i) ≤ 1) →
    (∀ (c : Fin m → E) i, ‖c i‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', c i' • a i')) →
    ∀ b : Fin m → (σ →₀ ℕ) → {f : MvPowerSeries σ E // IsBounded f}, (∀ i I, (b i I).1 = hasseDeriv I (a i)) →
      ∀ (c : Fin m → Q) i (ε : ℝ), 0 < ε → ∃ I, ‖c i‖ ≤ ‖∑ i', c i' * ξ (b i' I)‖ + ε

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

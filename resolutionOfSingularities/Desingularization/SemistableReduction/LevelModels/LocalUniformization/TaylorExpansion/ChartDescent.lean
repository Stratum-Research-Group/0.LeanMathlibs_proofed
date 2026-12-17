import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartNotions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsChartDescent : Prop :=
  ∀ (l K K' : IntermediateField k Ω) (S : ValuationChart w l) (T : Ω) (D : Subalgebra (groundValuationRing k w) Ω) (f : Polynomial Ω)
    (τ c : Ω) (C' : ValuationChart w K') (Ψ : Finset Ω), K = l ⊔ k⟮T⟯ → Transcendental l T → K ≤ K' →
    (∀ g ∈ D, g ∈ K) → D ≤ C'.R → (∀ g ∈ S.R ⊔ Algebra.adjoin (groundValuationRing k w) {T}, C'.HasMonomialDenominator D g) →
    (∀ i, f.coeff i ∈ S.R ⊔ Algebra.adjoin (groundValuationRing k w) {T}) → τ ∈ S.R ⊔ Algebra.adjoin (groundValuationRing k w) {T} → f.eval c = 0 →
    C'.HasMonomialDenominatorsOver ((S.R ⊔ Algebra.adjoin (groundValuationRing k w) {T}) ⊔ Algebra.adjoin (groundValuationRing k w) {c}) →
    C'.IsMonomial ((derivative f).eval c) →
    (∀ i, 2 ≤ i → C'.IsGroundMaximalIdealMultiple ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) ∧
      w ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) < 1) →
    (∀ a ∈ Ψ, a ∈ K ∧ C'.IsMonomial a) →
    ∃ C : ValuationChart w K, C.HasMonomialDenominatorsOver D ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧
      (∀ g ∈ K, (g ∈ C'.R → g ∈ C.R) ∧ (C'.IsMonomial g → C.IsMonomial g) ∧ (C'.IsGroundMaximalIdealMultiple g → C.IsGroundMaximalIdealMultiple g)) ∧
      ∀ g ∈ K, ∀ β, C'.IsMonomial β → g / β ∈ C'.R → ∃ β₀, C.IsMonomial β₀ ∧ w β₀ = w β ∧ g / β₀ ∈ C.R

variable {k Ω} in
noncomputable def modelSubalgebra {r : ℕ} (x0' : Ω) (x' : Fin r → Ω) : Subalgebra (groundValuationRing k w) Ω :=
  Algebra.adjoin (groundValuationRing k w) (insert x0' (Set.range x'))

end Desingularization.SemistableReduction.TerminalPresentations.ChartDescent

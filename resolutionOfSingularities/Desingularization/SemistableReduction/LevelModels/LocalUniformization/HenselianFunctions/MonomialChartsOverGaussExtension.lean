import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ExistsMonomialChartOverGaussExtension : Prop := ∀ (Z : LaterGaussExtension Y), IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  IsGaussTuple (normValuation Ω) K.val (allVars Z) (Fin.cons Y.ru Z.r) → ∀ A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ →
  ∀ Ψ : Finset ((Fin X.C₂.r → ℤ) × (Fin (Z.m + 1) → ℤ)),
  ∃ (C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), Specialization.IsProductChart Z A₂ C₂' A₂' ∧
    (∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) ∧
    ∀ q ∈ Ψ, C₂'.IsAdaptedMonomial ((∏ j, X.C₂.x j ^ q.1 j) * ∏ l, allVars Z l ^ q.2 l)

end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

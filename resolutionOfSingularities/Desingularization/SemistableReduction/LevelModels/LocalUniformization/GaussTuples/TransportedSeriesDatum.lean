import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
def ImageFieldTorusCoordinates : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration K₀ j T N a n),
    StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) Ω 1} (X : ChartTower p (adjoinParams K₀ T) a St.family ℓA) (Y : PushedValuationData X),
  ∃ (hK₀ : K₀ ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]) (T₀ : Fin (j + 1) → Ω),
    (∀ i (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : Ω) = T i → T₀ (Fin.castAdd 1 i) = Y.Q f) ∧ T₀ (Fin.natAdd j 0) = Y.u ∧
    adjoinParams (Y.Q.comp (inclusion hK₀)).fieldRange T₀ = Y.Q.fieldRange ∧
    Algebra.EssFiniteType k (Y.Q.comp (inclusion hK₀)).fieldRange ∧
    AlgebraicIndependent (Y.Q.comp (inclusion hK₀)).fieldRange T₀ ∧ HasMonomialLocalUniformizationEverywhere (normValuation Ω) (Y.Q.comp (inclusion hK₀)).fieldRange ∧
    IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) Y.Q.fieldRange) ∧ HasMonomialLocalUniformization (normValuation Ω) Y.Q.fieldRange ∧
    ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (Y.Q.comp (inclusion hK₀)).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (T₀ i') = if i' = Fin.castAdd 1 i then T₀ i' * (1 + a l) else T₀ i'
def UniformizerTorusExists : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}, Algebra.EssFiniteType k K → 0 < N →
  ∀ {p nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
  ∃ (Φ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) (l : Fin N), Φ.HasGroupLaw ∧
    (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).fieldRange, Φ.g f = f) ∧ Φ.g Y.u = Y.u * (1 + a l)
def TransportedSeriesDatumExists : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
    {p nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X) (A : FormalFlow K),
    HasMonomialLocalUniformization (normValuation Ω) Y.Q.fieldRange → (A.Sg : Set Ω) ⊆ X.C₁.R → (A.lawc : Ω) ∈ X.C₂.R → ∀ γ : ℝ≥0, 1 < γ →
    (A.radius < A.cap → ∃ (f : K) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Ω)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
      X.C₂.IsMonomial (f : Ω) ∧ X.C₂.IsMonomial (A.coeff e f)) →
  ∃ A₁ : FormalFlow Y.Q.fieldRange, A₁.cap = A.cap ∧ 0 < A₁.radius ∧ A₁.radius < A.radius * γ ∧
    (∀ (f₀ : K) (f g : adjoinParams K ![Y.u]) (f' : Y.Q.fieldRange) (e : ℕ), (f : Ω) = f₀ → (g : Ω) = A.coeff e f₀ →
      (f' : Ω) = Y.Q f → A₁.coeff e f' = Y.Q g) ∧
    (A₁.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f : adjoinParams K ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {Y.u}) ∧
    ∀ f' : Y.Q.fieldRange, (f' : Ω) = Y.u → A₁.τ f' = PowerSeries.C f'
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction

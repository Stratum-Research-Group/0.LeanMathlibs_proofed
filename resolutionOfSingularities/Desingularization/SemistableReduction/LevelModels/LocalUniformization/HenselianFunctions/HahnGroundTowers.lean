import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsChartExpNegEpsEqOne : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], (Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) →
  ∀ (K : IntermediateField k Ω), HasMonomialLocalUniformization (normValuation Ω) K → ¬ HasPositiveCorank (normValuation Ω) K → ∀ A, IsAffineModel (normValuation Ω) K A →
  ∃ C : ValuationChart (normValuation Ω) K, C.HasMonomialDenominatorsOver A ∧ C.expNegEps = 1

def FlowRingFormsOfToricRefinement : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], (Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) →
  ∀ (L : IntermediateField k Ω) (A : FormalFlow L) (C C' : ValuationChart (normValuation Ω) L) (z : Ω), IsToricRefinement C C' → z ∈ C.R → ‖z‖ < 1 →
  FlowCoeffsIntegral A C z → FlowCoeffsIntegral A C' z ∧ (HasUnitFlowCoeff A C z → HasUnitFlowCoeff A C' z)

def FlowLetterExtensionEvalSeries : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (z : L) (ℓ : EntireLetter k (restrictValuation (normValuation Ω) L) Ω 1),
  (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z * s 0) ^ e) (ℓ.act P s f)) →
  ∀ (C₁ C₂ : ValuationChart (normValuation Ω) L) (ν : chartSubring C₂) (T : (MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω)),
  HenselianLetterExtension ℓ C₁ C₂ ν T → (A.Sg : Set Ω) ⊆ C₁.R → ∀ zν : chartSubring C₂, (zν : L) * (ν : L) = z → ‖((zν : L) : Ω)‖ < 1 →
  ∀ (π₂ : chartSubring C₂ →+* Ω) (σ : Ω), IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (chartSubring C₂) 1) (evalPoint π₂ fun _ => σ) →
  ∀ (b : chartSubring C₁) (co : ℕ → chartSubring C₂), (b : Ω) ∈ A.Sg → (∀ e, ((co e : L) : Ω) = A.coeff e b) →
    HasSum (fun e => π₂ (co e) * (π₂ zν * σ) ^ e) (T (evalPoint π₂ fun _ => σ) b)

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def ExistsTowerForHahnGround : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K → HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a), (∀ t, (FF t).HasGroupLaw) → ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : StartingFamilyData (FF t₀) j₀)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)), IsAffineModel (normValuation _) K A → ∀ S₁ : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) →
  ∀ ρ₀ : ℝ≥0, 1 < ρ₀ → ∀ D : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) →
  ∃ (C₁ : ValuationChart (normValuation _) K) (ρA : ℝ≥0), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
    ∀ S₂ : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ X.ρA * ‖((X.νA : K) : AbsorbingWords.RealHahnSeriesField κ)‖₊ = 1 ∧
      (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : AbsorbingWords.RealHahnSeriesField κ))) ∧ 1 ≤ X.e ∧
      (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ HasGroupLawApproximation X ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) →
        X.Θ.act P s f = P f ∧ X.Θi.act P s f = P f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsJacobianDerivationsOver (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → ParameterFamily K a)
    (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) : Prop :=
  ∀ (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0),
  (∀ i, 0 < r i ∧ r i < 1) → IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r →
  ∀ (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω), (∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) →
  (∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) →
  IsFull (normValuation Ω) K →
  ∃ θ₀ : ℝ≥0, θ₀ < 1 ∧ ∀ C'' : ValuationChart (normValuation Ω) K, X.C₁.IsRefinedBy C'' → θ₀ < C''.expNegEps →
    ∃ D : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Derivation k Qb.fieldRange Ω,
      (∀ i (f : Qb.fieldRange), ‖D i f‖₊ * C''.expNegEps ^ 2 ≤ ‖(f : Ω)‖₊) ∧
      ∀ τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange,
      (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.coord i → (τ (Sum.inl i) : Ω) = Qb f) →
      (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.logScale i → (ν (Sum.inl i) : Ω) = Qb f) →
      (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
        (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
      X.C₁.expNegEps ≤ ‖Matrix.det (Matrix.of fun i j => D i (τ j) / (ν j : Ω))‖₊
end

def ExistsJacobianDerivations : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  ExistsJacobianDerivationsOver p K a FF ℓA

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

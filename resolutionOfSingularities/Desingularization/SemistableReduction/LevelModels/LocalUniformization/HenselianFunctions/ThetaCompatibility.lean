import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def ThetaActionCompatible : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt),
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsRefinedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Bool → (MvPolynomial (Fin e) (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)),
    (∀ b, HenselianLetterExtension (if b then Θ else Θi) D.baseChart C ⟨ν, hν⟩ (T b)) →
    ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) →
        restrictToChartRing D.baseChart h₁ (D.thetaAction b s (π.comp (Subalgebra.inclusion h))) =
        T b (evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ⟨ν, hν⟩ * s i)) ∧
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsRefinedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Fin nA → (MvPolynomial (Fin 1) (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)),
    (∀ l, HenselianLetterExtension (ℓA l) D.baseChart C ⟨ν, hν⟩ (T l)) →
    ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ l c, ‖c‖₊ ≤ D.ρ → ‖c‖₊ * ‖(ν : Ω)‖₊ ≤ 1 → restrictToChartRing D.baseChart h₁ (D.axisAction l c (π.comp (Subalgebra.inclusion h))) =
        T l (evalPoint (restrictToChartRing C h₂ π) fun _ => restrictToChartRing C h₂ π ⟨ν, hν⟩ * c))

def ExistsTowerData : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω) → MemLocalHenselizationEventually k Ω → DenseValueGroupOfPositiveCorank k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K →
  IsFull (normValuation Ω) K → HasPositiveCorank (normValuation Ω) K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
  (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) (S : ProductAtlas K a),
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ D : TowerData S TH Lt, (S.eA (D.j 0)).HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, (S.eA (D.j 0)).IsAdaptedMonomial ψ) ∧ θ₀ < D.θ ∧
    D.θ < (S.eA (D.j 0)).expNegEps ^ 4

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart

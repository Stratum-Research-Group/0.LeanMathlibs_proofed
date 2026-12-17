import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartTowerData
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.LocalMonomialization

def LetterActionsAgreeWithExtensions : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt),
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : MonomialChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Bool → (MvPolynomial (Fin e) (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)),
    (∀ b, IsMonomialActionExtension (if b then Θ else Θi) D.baseChart C ⟨ν, hν⟩ (T b)) →
    ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) →
        restrictToChartRing D.baseChart h₁ (D.thetaAction b s (π.comp (Subalgebra.inclusion h))) =
        T b (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ⟨ν, hν⟩ * s i)) ∧
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : MonomialChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Fin nA → (MvPolynomial (Fin 1) (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)),
    (∀ l, IsMonomialActionExtension (ℓA l) D.baseChart C ⟨ν, hν⟩ (T l)) →
    ∀ (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ l c, ‖c‖₊ ≤ D.ρ → ‖c‖₊ * ‖(ν : Ω)‖₊ ≤ 1 → restrictToChartRing D.baseChart h₁ (D.extraLetterAction l c (π.comp (Subalgebra.inclusion h))) =
        T l (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C h₂ π) fun _ => restrictToChartRing C h₂ π ⟨ν, hν⟩ * c))

def ExistsChartTowerData : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  LargeField k Ω → HenselizationInProductCharts k Ω → DenseValueGroup k Ω → ∀ (K : IntermediateField k Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) → HasLocalMonomialization (normValuation Ω) K →
  IsFullValuation (normValuation Ω) K → HasPosCorank (normValuation Ω) K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e)
  (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (S : ProductChartAtlas K a),
  ∀ (A : Subalgebra k Ω), IsAffineModel (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ D : ChartTowerData S TH Lt, (S.eA (D.j 0)).HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, (S.eA (D.j 0)).IsAdaptedMonomial ψ) ∧ θ₀ < D.θ ∧
    D.θ < (S.eA (D.j 0)).infLogJacobianValuation ^ 4

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartTowerLevels
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.LocalMonomialization

def LetterMapsEqTowerExtensions : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt),
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ centerSubring C) (T : Bool → (MvPolynomial (Fin e) (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)),
    (∀ b, IsHenselianLetterExtension (if b then Θ else Θi) D.baseChart C ⟨ν, hν⟩ (T b)) →
    ∀ (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
      ∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) →
        restrictToCenterSubring D.baseChart h₁ (D.thetaAction b s (π.comp (Subalgebra.inclusion h))) =
        T b (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * s i)) ∧
  (∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ centerSubring C) (T : Fin nA → (MvPolynomial (Fin 1) (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)),
    (∀ l, IsHenselianLetterExtension (ℓA l) D.baseChart C ⟨ν, hν⟩ (T l)) →
    ∀ (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
      ∀ l c, ‖c‖₊ ≤ D.ρ → ‖c‖₊ * ‖(ν : Ω)‖₊ ≤ 1 → restrictToCenterSubring D.baseChart h₁ (D.extraLetterAction l c (π.comp (Subalgebra.inclusion h))) =
        T l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun _ => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * c))

def ExistsTowerDatumAdaptedToAffine : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeHahnField k Ω → HenselizationInProductCharts k Ω → ValueGroupDense k Ω → ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K →
  IsFull (normValuation Ω) K → CorankPos κg K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
  (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (S : ProductChartAtlas κg K a),
  ∀ (A : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ D : ChartTower S TH Lt, (S.chart (D.j 0)).HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, (S.chart (D.j 0)).IsAdaptedMonomial ψ) ∧ θ₀ < D.θ ∧
    D.θ < (S.chart (D.j 0)).infLogJacobianNorm ^ 4

end Desingularization.LogResolution.PushedBall.ChartPointTower

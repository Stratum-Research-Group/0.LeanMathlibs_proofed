import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDomainDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def mapPointByAut (Z : LaterGaussExtension Y) (h : Ω ≃ₐ[k] Ω) (P : BallDynamics.ChartPoint Z) : BallDynamics.ChartPoint Z := (((h : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp P.1, fun i => h (P.2 i))

def familyPoint (Z : LaterGaussExtension Y) (b : Bool) (t : Fin n) (P : BallDynamics.ChartPoint Z) : BallDynamics.ChartPoint Z := (X.mφ b t P.1, P.2)

def IsIsometricExtension (Z : LaterGaussExtension Y) (t : Fin n) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams K a, g f = (FF t).g f) ∧ g Y.u = Y.u ∧ ∀ i, g (Z.b i) = Z.b i

theorem stabilityHypotheses_domainEqUnitBall_and {Z : LaterGaussExtension Y} {D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)} {J : Set (Fin n)}
    {R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : StabilityHypotheses Z D J R₀ A₀) :
    BallDynamics.DomainEqUnitBall Z D R₀ ∧ R₀.HasMonomialDenominatorsOver A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z)) ∧
      (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

def ConjugationProperty : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∀ P ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u),
    (∃ P'' ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), familyPoint Z true t P = mapPointByAut Z g P'') ∧
    ∃ P'' ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), familyPoint Z false t P = mapPointByAut Z g.symm P''

end
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

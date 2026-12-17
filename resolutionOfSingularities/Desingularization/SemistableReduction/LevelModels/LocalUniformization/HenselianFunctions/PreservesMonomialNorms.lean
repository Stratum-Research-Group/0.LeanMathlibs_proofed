import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def PreservesMonomialNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ A₀, h f ∈ S) ∧ ∀ π, IsInUnitBall (normValuation Ω) S R₀.x π → ∀ m ∈ A₀, ∀ μ ∈ A₀, R₀.IsMonomial μ → m / μ ∈ R₀.R →
    ∀ m' μ' : S, (m' : Ω) = h m → (μ' : Ω) = h μ → normValuation Ω (π μ') = normValuation Ω μ ∧ normValuation Ω (π m') ≤ normValuation Ω μ

def StabilityHypotheses (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Prop :=
  D.Lev = BallDynamics.level Z ∧ D.Θ = BallDynamics.theta Z true ∧ D.Θi = BallDynamics.theta Z false ∧ D.Close = BallDynamics.AreClose Z ∧ D.E0 = BallDynamics.IsConjugateOfIdentity Z ∧
  D.E1 = BallDynamics.IsConjugateOverGenericPoint Z ∧ D.Gen = BallDynamics.IsGenericParameter Z ∧ D.b1 = BallDynamics.SameUnitBall Z ∧
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ IsLargeExtension k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k ∧
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 ∧ p.Prime ∧ CharP k p ∧
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) ∧
  (∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
    IsStable Z.R₁ a g) ∧
  BallDynamics.DomainEqUnitBall Z D R₀ ∧ R₀.HasMonomialDenominatorsOver A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z)) ∧
  (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R

def PreservesMonomialNormsOfFamilyAutomorphisms : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → PreservesMonomialNorms R₀ A₀ S g ∧ PreservesMonomialNorms R₀ A₀ S g.symm

def PreservesMonomialNormsOfTorusAutomorphisms : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →
  ∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → PreservesMonomialNorms R₀ A₀ S g ∧ PreservesMonomialNorms R₀ A₀ S g.symm

end
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

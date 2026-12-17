import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.TorusActionEqualizer
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def MonomialNormBound {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S : Subalgebra k Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ A₀, h f ∈ S) ∧ ∀ π, IsInUnitBall (normValuation Ω) S R₀.x π → ∀ m ∈ A₀, ∀ μ ∈ A₀, R₀.IsMonomial μ → m / μ ∈ R₀.R →
    ∀ m' μ' : S, (m' : Ω) = h m → (μ' : Ω) = h μ → normValuation Ω (π μ') = normValuation Ω μ ∧ normValuation Ω (π m') ≤ normValuation Ω μ

def StabilityHypotheses (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) : Prop :=
  D.Lev = ChartDynamics.levelSet Z ∧ D.Θ = ChartDynamics.thetaMap Z true ∧ D.Θi = ChartDynamics.thetaMap Z false ∧ D.Close = ChartDynamics.IsClose Z ∧ D.E0 = ChartDynamics.IsConjugateOfIdentity Z ∧
  D.E1 = ChartDynamics.IsConjugateOverChartPoint Z ∧ D.Gen = ChartDynamics.IsGenericParam Z ∧ D.b1 = ChartDynamics.SameChartBall Z ∧
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ IsLargeHahnField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.LogResolution.IsPerfectPrimeField k ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 ∧ p.Prime ∧ CharP k p ∧
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) ∧
  (∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
    MapsCenterToHenselization Y.pushedGround Z.R₁ a g) ∧
  ChartDynamics.IsUnitBallOfDynamics Z D R₀ ∧ R₀.HasMonomialDenominators A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)) ∧
  (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R

def MonomialNormBoundFamilies : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → MonomialNormBound R₀ A₀ S g ∧ MonomialNormBound R₀ A₀ S g.symm

def MonomialNormBoundTori : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → MonomialNormBound R₀ A₀ S g ∧ MonomialNormBound R₀ A₀ S g.symm

end
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

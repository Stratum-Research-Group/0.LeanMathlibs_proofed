import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.StabilityInHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def MonomialNormBound {K' : IntermediateField k Ω} (R₀ : MonomialChart (normValuation Ω) K') (A₀ S : Subalgebra k Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ A₀, h f ∈ S) ∧ ∀ π, InUnitBall (normValuation Ω) S R₀.x π → ∀ m ∈ A₀, ∀ μ ∈ A₀, R₀.IsMonomial μ → m / μ ∈ R₀.R →
    ∀ m' μ' : S, (m' : Ω) = h m → (μ' : Ω) = h μ → normValuation Ω (π μ') = normValuation Ω μ ∧ normValuation Ω (π m') ≤ normValuation Ω μ

def StabilityHypotheses (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) : Prop :=
  D.Lev = TowerExtensions.levelSet Z ∧ D.Θ = TowerExtensions.actParameter Z true ∧ D.Θi = TowerExtensions.actParameter Z false ∧ D.Close = TowerExtensions.Close Z ∧ D.E0 = TowerExtensions.IsConjugateOfIdentity Z ∧
  D.E1 = TowerExtensions.IsConjugateOfLaterIdentity Z ∧ D.Gen = TowerExtensions.IsGenericParameter Z ∧ D.b1 = TowerExtensions.SameUnitBall Z ∧
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ LargeField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.PerfectBaseField k ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 ∧ p.Prime ∧ CharP k p ∧
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) ∧
  (∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
    IsStableInHenselization Z.R₁ a g) ∧
  TowerExtensions.UnitBallEq Z D R₀ ∧ R₀.HasMonomialDenominatorsOver A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (TowerExtensions.parameterAndGaussVariables Z)) ∧
  (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R

def MonomialNormBoundFamilies : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → MonomialNormBound R₀ A₀ S g ∧ MonomialNormBound R₀ A₀ S g.symm

def MonomialNormBoundTori : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → MonomialNormBound R₀ A₀ S g ∧ MonomialNormBound R₀ A₀ S g.symm

end
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows

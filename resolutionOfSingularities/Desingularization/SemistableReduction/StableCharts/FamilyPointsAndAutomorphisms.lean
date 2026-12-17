import Desingularization.SemistableReduction.StableCharts.LocalHenselizationMembership
import Desingularization.HenselianFunctions.TranslationDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def autPoint (Z : LaterGaussExtension Y) (h : Ω ≃ₐ[k] Ω) (P : TowerExtensions.Point Z) : TowerExtensions.Point Z := ((h : Ω →ₐ[k] Ω).comp P.1, fun i => h (P.2 i))

def familyPoint (Z : LaterGaussExtension Y) (b : Bool) (t : Fin n) (P : TowerExtensions.Point Z) : TowerExtensions.Point Z := (X.mφ b t P.1, P.2)

def IsCompatibleAutomorphism (Z : LaterGaussExtension Y) (t : Fin n) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) ∧ g Y.u = Y.u ∧ ∀ i, g (Z.b i) = Z.b i

theorem chart_properties_of_hypotheses {Z : LaterGaussExtension Y} {D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)} {J : Set (Fin n)}
    {R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {A₀ : Subalgebra k Ω} (h : StabilityHypotheses Z D J R₀ A₀) :
    TowerExtensions.UnitBallEq Z D R₀ ∧ R₀.HasMonomialDenominatorsOver A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (TowerExtensions.parameterAndGaussVariables Z)) ∧
      (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

def FamilyConjugation : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g → ∀ P ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u),
    (∃ P'' ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u), familyPoint Z true t P = autPoint Z g P'') ∧
    ∃ P'' ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u), familyPoint Z false t P = autPoint Z g.symm P''

end
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows

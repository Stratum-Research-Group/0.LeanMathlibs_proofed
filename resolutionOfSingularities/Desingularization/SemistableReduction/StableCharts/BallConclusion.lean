import Desingularization.SemistableReduction.StableCharts.PointsOverUnitBall
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def BallConclusionOnChart (Z : LaterGaussExtension Y) (R₁ : MonomialChart (normValuation Ω) Z.Qb.fieldRange) (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (π : R₀.R →ₐ[k] Ω) : Prop :=
  ∃ π₁, InUnitBall (normValuation Ω) R₁.R R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : chartSubring X.C₂ →+* Ω,
        (∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : chartSubring X.C₁) (f₁ : R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneParameterTranslate X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', InUnitBall (normValuation Ω) R₁.R R₁.x π₁' ∧
          IsOneParameterTranslate X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')

abbrev BallConclusion (Z : LaterGaussExtension Y) (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (π : R₀.R →ₐ[k] Ω) : Prop :=
  BallConclusionOnChart Z Z.R₁ R₀ π

def withFirstChart (Z : LaterGaussExtension Y) (R₁' : MonomialChart (normValuation Ω) Z.Qb.fieldRange)
    (hden : R₁'.HasMonomialDenominatorsOver (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb))
    (hmono : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i))
    (habove : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)))
    (hnu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) : LaterGaussExtension Y :=
  { Z with R₁ := R₁', den := hden, mono := hmono, above := habove, nu := hnu }

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

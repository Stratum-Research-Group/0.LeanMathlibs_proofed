import Desingularization.LogResolution.StableChartRefinement.ThetaPushDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def UniformlyNearOfClose (Y : PushedValuation X) : Prop :=
  ∀ Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) →
  ∀ π : X.C₁.R →ₐ[k] Ω,
    (∃ θu : ℝ, θu < 1 ∧ ∀ (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (g : Ω) = f → ‖π f - Q' g‖ ≤ θu) →
    (∀ i (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (f : Ω) = X.C₁.coords i → (g : Ω) = f →
      ‖π f - Q' g‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (g : Ω) = f → ‖π f - Q' g‖ ≤ θ * ‖Q' g‖

end

def UniformlyNearOfCloseAmbient : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X),
  StandingHypotheses K₀ T a FF ℓA X Y → PushedJacobianBound.{u} → HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange → IsFull (normValuation _) Y.Q.fieldRange → UniformlyNearOfClose Y

end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness

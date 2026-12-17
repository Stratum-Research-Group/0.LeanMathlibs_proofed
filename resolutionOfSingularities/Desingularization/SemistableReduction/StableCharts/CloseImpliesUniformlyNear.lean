import Desingularization.SemistableReduction.StableCharts.ThetaPush
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

def CloseImpliesUniformlyNear (Y : PushedEmbedding X) : Prop :=
  ∀ Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) →
  ∀ π : X.C₁.R →ₐ[k] Ω,
    (∀ (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (g : Ω) = f → ‖π f - Q' g‖ < 1) →
    (∀ i (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (f : Ω) = X.C₁.coordinates i → (g : Ω) = f →
      ‖π f - Q' g‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ (f : X.C₁.R) (g : adjoinTuple K ![Y.u]), (g : Ω) = f → ‖π f - Q' g‖ ≤ θ * ‖Q' g‖

end

def CloseImpliesUniformlyNearStanding : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → JacobianBound.{u} → HasLocalMonomialization (normValuation _) Y.Q.fieldRange → IsFullValuation (normValuation _) Y.Q.fieldRange → CloseImpliesUniformlyNear Y

end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

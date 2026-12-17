import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageChartHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def RegularAtCenterOfStandardEtale : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (π : k) (x0 : Ω) (x : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) (θ : Ω)
    (G : Polynomial Ω),
    IsAffineModel w K (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) →
    AlgebraicIndependent k (Sum.elim x (Sum.elim y W)) →
    π ≠ 0 → w (algebraMap k Ω π) < 1 → x0 * ∏ i, x i = algebraMap k Ω π →
    G.Monic → (∀ i, G.coeff i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) →
    G.eval θ = 0 → w ((derivative G).eval θ) = 1 →
    w x0 < 1 → (∀ i, w (x i) < 1) → (∀ j, w (y j) < 1) →
    ∃ (c' s' : ℕ) (y' : Fin c' → Ω) (W' : Fin s' → Ω), c' + s' = c + s ∧
      (∀ j, y' j ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) ∧ w (y' j) < 1) ∧
      (∀ l, W' l ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))))) ∧ ResiduesAlgebraicIndependent k w W' ∧ ResidueSeparableOver w (localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))))) W' ∧
      (∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))), w f < 1 →
        MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))))) (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y')) f)
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ResidueTrdegAttainedAtCenter : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesChartRing Z H₀ →
  ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∃ (m : ℕ) (W : Fin m → Ω),
    (∀ l, W l ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))) ∧ ResiduesAlgebraicIndependent k (normValuation Ω) W ∧
    m = residueTrdeg k (restrictValuation (normValuation Ω) ϑ.fieldRange)

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LocalUniformization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

noncomputable def coordSubalgebra {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) : Subalgebra (groundValuationRing k w) Ω :=
  Algebra.adjoin (groundValuationRing k w) ({S.x0} ∪ Set.range S.x ∪ Set.range S.y ∪ Set.range S.W)

def IsStandardForm {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ coordSubalgebra S) ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    (S.R : Set Ω) = localizationAtCenter w (coordSubalgebra S ⊔ Algebra.adjoin (groundValuationRing k w) {θ})

def IsMinimalStandardForm {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) (θ : Ω) (G : Polynomial Ω) : Prop :=
  IsStandardForm S θ G ∧ ∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ coordSubalgebra S) → F.eval θ = 0 →
    ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ coordSubalgebra S) ∧ F = G * Q

def IsCoordSubalgebraIntegrallyClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) : Prop :=
  ∀ a ∈ coordSubalgebra S, ∀ b ∈ coordSubalgebra S, b ≠ 0 → IsIntegral (coordSubalgebra S) (a / b) → a / b ∈ coordSubalgebra S

def HasInjectiveLocalModelMap {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) : Prop :=
  ∃ f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing (groundValuationRing k w) S.r S.c S.s ⟨S.π, S.pi_lt.le⟩ →ₐ[groundValuationRing k w] Ω, Function.Injective f ∧
    f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ 0) = S.x0 ∧
    (∀ i : Fin S.r, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ i.succ) = S.x i) ∧
    (∀ j, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.smallVar _ _ _ _ _ j) = S.y j) ∧ (∀ l, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar _ _ _ _ _ l) = S.W l)

def HasDescendedChart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : ValuationChart w K) : Prop :=
  ∀ r c s : ℕ, S.r = r → S.c = c → S.s = s →
    ∃ (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K) (W : Fin s → K),
      (∀ f : K, f ∈ R ↔ (f : Ω) ∈ S.R) ∧
      Desingularization.SemistableReduction.PositiveCharUniformization.IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) ⟨S.π, S.pi_lt.le⟩ R x y W ∧
      (∀ ψ : K, S.IsMonomial (ψ : Ω) → Desingularization.SemistableReduction.PositiveCharUniformization.IsMonomial R x ψ) ∧
      (∀ ψ : K, S.IsGroundMaximalIdealMultiple (ψ : Ω) → Desingularization.SemistableReduction.PositiveCharUniformization.IsPseudouniformizerMultiple R ψ)

def AllChartsHaveStandardForm (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : ValuationChart w K), ∃ θ G, IsStandardForm S θ G

def AllCoordSubalgebrasIntegrallyClosed (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : ValuationChart w K), IsCoordSubalgebraIntegrallyClosed S

def HasMinimalStandardFormOfNormal (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : ValuationChart w K), IsCoordSubalgebraIntegrallyClosed S → (∃ θ G, IsStandardForm S θ G) → ∃ θ G, IsMinimalStandardForm S θ G

def ForallAmbientField (p : ℕ)
    (X : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0), CharP Ω p → IsAlgClosed Ω →
    IsCompleteValuation w → X k Ω w

def HasMonomialLocalUniformizationOnSubfields (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.SemistableReduction.TerminalPresentations.IsRankOneValuedFunctionField k (restrictValuation w K) → HasMonomialLocalUniformization w K

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent

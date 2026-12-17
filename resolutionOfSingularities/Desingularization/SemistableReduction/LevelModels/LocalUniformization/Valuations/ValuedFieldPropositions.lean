import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def IsAdmissibleBase : Prop :=
  (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))

variable {k Ω} in
def MemClosure (F : IntermediateField k Ω) (a : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε

def HenselizationIsImmediateField : Prop :=
  ∀ F : IntermediateField k Ω, (∃ E : IntermediateField k Ω, (E : Set Ω) = henselization w F) ∧
    (F : Set Ω) ⊆ henselization w F ∧
    (∀ L : IntermediateField k Ω, (L : Set Ω) ⊆ henselization w F → henselization w L ⊆ henselization w F) ∧
    (∀ E : IntermediateField k Ω, (E : Set Ω) = henselization w F →
      IsImmediate w F E ∧ henselization w E = E ∧ ∀ T, ValuationChartsAndHenselization.infDist w T E = ValuationChartsAndHenselization.infDist w T F)

def NewtonPolygonRootCount : Prop :=
  ∀ (G : Polynomial Ω) (ρ : ℝ≥0) (n : ℕ), G ≠ 0 → 0 < ρ →
    (∀ i, w (G.coeff i) * ρ ^ i ≤ w (G.coeff n) * ρ ^ n) →
    ((∀ i, n < i → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ ≤ ρ).card = n) ∧
    ((∀ i, i < n → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ < ρ).card = n)

def HenselizationIsConjugateInvariant : Prop := ∀ F E : IntermediateField k Ω, (E : Set Ω) = henselization w F → IsConjugateInvariantValuation w E

def ConjugateInvariantHenselianIntegral : Prop :=
  ∀ F : IntermediateField k Ω, IsConjugateInvariantValuation w F →
    henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → IsConjugateInvariantValuation w L

def KrasnerLemma : Prop :=
  ∀ (F L : IntermediateField k Ω) (a b : Ω), F ≤ L → IsConjugateInvariantValuation w L → IsSeparable F a → b ∈ L →
    (∀ a', aeval a' (minpoly F a) = 0 → a' ≠ a → w (a - b) < w (a - a')) → a ∈ L

def HenselNewtonUnivariate : Prop :=
  (∀ (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω),
    (∀ i, G.coeff i ∈ henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ henselization w F →
    w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
    ∃ θ ∈ henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀)) ∧
  ∀ (G : Polynomial Ω) (θ θ' : Ω), (∀ i, w (G.coeff i) ≤ 1) → w θ ≤ 1 → G.eval θ = 0 → G.eval θ' = 0 →
    w (θ' - θ) < w ((derivative G).eval θ) → θ' = θ

def HenselNewtonMultivariate : Prop :=
  ∀ (F : IntermediateField k Ω) (n : ℕ) (G : Fin n → MvPolynomial (Fin n) Ω) (X₀ : Fin n → Ω) (J : Ω),
    (∀ i d, (G i).coeff d ∈ henselization w F ∧ w ((G i).coeff d) ≤ 1) → (∀ j, X₀ j ∈ henselization w F ∧ w (X₀ j) ≤ 1) →
    J = Matrix.det (Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i))) →
    (∀ i, w (MvPolynomial.eval X₀ (G i)) < w J ^ 2) →
    ∃ X : Fin n → Ω, (∀ j, X j ∈ henselization w F) ∧ (∀ i, MvPolynomial.eval X (G i) = 0) ∧
      (∀ j, w (X j - X₀ j) < w J) ∧
      (∀ δ : ℝ≥0, (∀ i, w (MvPolynomial.eval X₀ (G i)) ≤ δ) → ∀ j, w (X j - X₀ j) * w J ≤ δ) ∧
      ∀ X' : Fin n → Ω, (∀ i, MvPolynomial.eval X' (G i) = 0) → (∀ j, w (X' j - X₀ j) < w J) → X' = X

def HenselizationGeneratedByHenselRoot : Prop :=
  ∀ (F : IntermediateField k Ω) (s : Finset Ω), (↑s : Set Ω) ⊆ henselization w F →
    ∃ (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω), A.FG ∧ (A : Set Ω) ⊆ F ∧ (∀ f ∈ A, w f ≤ 1) ∧
      IsHenselRoot w A G θ₀ θ ∧ θ ∈ henselization w F ∧ G = (minpoly F θ).map (algebraMap F Ω) ∧
      ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯

def RationalRankResidueTrdegProperties : Prop :=
  ∀ l K : IntermediateField k Ω, l ≤ K →
    ((∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) → SameRationalRankResidueTrdeg w l K) ∧
    (Algebra.EssFiniteType k K → rationalRank k (restrictValuation w l) ≤ rationalRank k (restrictValuation w K) ∧
      residueTrdeg k (restrictValuation w l) ≤ residueTrdeg k (restrictValuation w K)) ∧
    (Algebra.EssFiniteType k K → SameRationalRankResidueTrdeg w l K →
      ∀ a, IsIntegral K a → a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a)

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations

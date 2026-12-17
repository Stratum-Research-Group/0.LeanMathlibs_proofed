import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def trivialValuation : Prop :=
  (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))

variable {k Ω} in
def MemAlgebraicClosure (F : IntermediateField k Ω) (a : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε

variable {k Ω} in
def typeFourPoint (C : IntermediateField k Ω) (T : Ω) : Prop :=
  0 < LocalUniformization.dist w T C ∧ ∀ c ∈ C, w (T - c) ≠ LocalUniformization.dist w T C

def HenselizationUniversalProperty : Prop :=
  ∀ F : IntermediateField k Ω, (∃ E : IntermediateField k Ω, (E : Set Ω) = henselization w F) ∧
    (F : Set Ω) ⊆ henselization w F ∧
    (∀ L : IntermediateField k Ω, (L : Set Ω) ⊆ henselization w F → henselization w L ⊆ henselization w F) ∧
    (∀ E : IntermediateField k Ω, (E : Set Ω) = henselization w F →
      IsImmediate w F E ∧ henselization w E = E ∧ ∀ T, LocalUniformization.dist w T E = LocalUniformization.dist w T F)

def NewtonPolygon : Prop :=
  ∀ (G : Polynomial Ω) (ρ : ℝ≥0) (n : ℕ), G ≠ 0 → 0 < ρ →
    (∀ i, w (G.coeff i) * ρ ^ i ≤ w (G.coeff n) * ρ ^ n) →
    ((∀ i, n < i → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ ≤ ρ).card = n) ∧
    ((∀ i, i < n → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ < ρ).card = n)

def HenselizationHasIsomorphicValueGroup : Prop := ∀ F E : IntermediateField k Ω, (E : Set Ω) = henselization w F → HasIsomorphicValueGroup w E

def IsomorphismLifts : Prop :=
  ∀ F : IntermediateField k Ω, HasIsomorphicValueGroup w F →
    henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → HasIsomorphicValueGroup w L

def KrasnerLemma : Prop :=
  ∀ (F L : IntermediateField k Ω) (a b : Ω), F ≤ L → HasIsomorphicValueGroup w L → IsSeparable F a → b ∈ L →
    (∀ a', aeval a' (minpoly F a) = 0 → a' ≠ a → w (a - b) < w (a - a')) → a ∈ L

def KrasnerApproximation : Prop :=
  ∀ (l E : IntermediateField k Ω) (c : Ω) (ε : ℝ≥0), (E : Set Ω) = henselization w l → IsSeparable E c → 0 < ε →
    ∃ c' : Ω, w (c' - c) < ε ∧ IsSeparable l c' ∧ E ⊔ k⟮c'⟯ = E ⊔ k⟮c⟯ ∧
      (minpoly l c').map (algebraMap l Ω) = (minpoly E c').map (algebraMap E Ω)

def HenselLemma : Prop :=
  (∀ (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω),
    (∀ i, G.coeff i ∈ henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ henselization w F →
    w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
    ∃ θ ∈ henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀)) ∧
  ∀ (G : Polynomial Ω) (θ θ' : Ω), (∀ i, w (G.coeff i) ≤ 1) → w θ ≤ 1 → G.eval θ = 0 → G.eval θ' = 0 →
    w (θ' - θ) < w ((derivative G).eval θ) → θ' = θ

def MultivariateHenselLemma : Prop :=
  ∀ (F : IntermediateField k Ω) (n : ℕ) (G : Fin n → MvPolynomial (Fin n) Ω) (X₀ : Fin n → Ω) (J : Ω),
    (∀ i d, (G i).coeff d ∈ henselization w F ∧ w ((G i).coeff d) ≤ 1) → (∀ j, X₀ j ∈ henselization w F ∧ w (X₀ j) ≤ 1) →
    J = Matrix.det (Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i))) →
    (∀ i, w (MvPolynomial.eval X₀ (G i)) < w J ^ 2) →
    ∃ X : Fin n → Ω, (∀ j, X j ∈ henselization w F) ∧ (∀ i, MvPolynomial.eval X (G i) = 0) ∧
      (∀ j, w (X j - X₀ j) < w J) ∧
      (∀ δ : ℝ≥0, (∀ i, w (MvPolynomial.eval X₀ (G i)) ≤ δ) → ∀ j, w (X j - X₀ j) * w J ≤ δ) ∧
      ∀ X' : Fin n → Ω, (∀ i, MvPolynomial.eval X' (G i) = 0) → (∀ j, w (X' j - X₀ j) < w J) → X' = X

def HenselizationIsImmediate : Prop :=
  ∀ (F : IntermediateField k Ω) (s : Finset Ω), (↑s : Set Ω) ⊆ henselization w F →
    ∃ (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω), A.FG ∧ (A : Set Ω) ⊆ F ∧ (∀ f ∈ A, w f ≤ 1) ∧
      henselRoot w A G θ₀ θ ∧ θ ∈ henselization w F ∧ G = (minpoly F θ).map (algebraMap F Ω) ∧
      ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯

def HenselizationOfFiniteExtension : Prop :=
  ∀ (F : IntermediateField k Ω), ∀ a ∈ henselization w F, ∃ s : Finset Ω, (↑s : Set Ω) ⊆ F ∧
    a ∈ henselization w (adjoin k (↑s : Set Ω))

def AlgebraicClosureExtension : Prop :=
  ∀ (C L : IntermediateField k Ω) (a : Ω), IsAlgClosed C → (∀ b ∈ L, MemAlgebraicClosure w C b) → IsIntegral L a →
    MemAlgebraicClosure w C a

def RationalRankResidueTranscendenceDegreeBounds : Prop :=
  ∀ l K : IntermediateField k Ω, l ≤ K →
    ((∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) → HasSameRationalRankAndResidueTranscendenceDegree w l K) ∧
    (Algebra.EssFiniteType k K → rationalRank k (restrict w l) ≤ rationalRank k (restrict w K) ∧
      residueTranscendenceDegree k (restrict w l) ≤ residueTranscendenceDegree k (restrict w K)) ∧
    (Algebra.EssFiniteType k K → HasSameRationalRankAndResidueTranscendenceDegree w l K →
      ∀ a, IsIntegral K a → a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a)

def LocalUniformizationOfHasPositiveCorank : Prop :=
  ∀ (E : IntermediateField k Ω) (T a : Ω) (j : ℕ), HasIsomorphicValueGroup w E → a ∈ E →
    w (T ^ p ^ j - a) < LocalUniformization.dist w T E ^ p ^ j →
    (∀ i < j, ∀ b ∈ E, LocalUniformization.dist w T E ^ p ^ i ≤ w (T ^ p ^ i - b)) →
    ∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ E) → G.natDegree < p ^ j →
      ∀ τ, G.eval τ = 0 → LocalUniformization.dist w T E ≤ w (T - τ)

def LocalUniformizationOfIsImmediate : Prop :=
  ∀ (E : IntermediateField k Ω) (T a : Ω) (j : ℕ), w (T ^ p ^ j - a) < LocalUniformization.dist w T E ^ p ^ j → a ∈ E →
    (∀ i < j, ∀ b ∈ E, LocalUniformization.dist w T E ^ p ^ i ≤ w (T ^ p ^ i - b)) →
    ∀ b ∈ E, LocalUniformization.dist w T E ^ p ^ j ≤ w (a - b ^ p)

def DerivationExtends : Prop :=
  ∀ (K F : IntermediateField k Ω) (h : K ≤ F), (∀ a ∈ F, IsSeparable K a) →
    (∀ D : Derivation k K Ω, ∃ D' : Derivation k F Ω, ∀ a : K, D' ⟨a, h a.2⟩ = D a) ∧
    (∀ D₁ D₂ : Derivation k F Ω, (∀ a : K, D₁ ⟨a, h a.2⟩ = D₂ ⟨a, h a.2⟩) → D₁ = D₂) ∧
    ((F : Set Ω) ⊆ henselization w K → ∀ (D : Derivation k F Ω) (M : ℝ≥0),
      (∀ a : K, w (D ⟨a, h a.2⟩) ≤ M * w (a : Ω)) → ∀ a : F, w (D a) ≤ M * w (a : Ω))

def DerivationTranscendental : Prop :=
  ∀ (C F : IntermediateField k Ω) (T : Ω), IsAlgClosed C → (F : Set Ω) = henselization w (C ⊔ k⟮T⟯) →
    0 < LocalUniformization.dist w T C → ∃ D : Derivation k F Ω, (∀ a : F, (a : Ω) ∈ C → D a = 0) ∧
      (∀ a : F, (a : Ω) = T → D a = 1) ∧ (∀ a : F, D a ∈ F) ∧
      ∀ a : F, w (D a) * LocalUniformization.dist w T C ≤ w (a : Ω)

def SeparabilityCriterion : Prop :=
  ∀ (C F : IntermediateField k Ω) (D : Derivation k F Ω) (S T : F), IsAlgClosed C → C ≤ F →
    (∀ a : F, (a : Ω) ∈ C → D a = 0) → D S ≠ 0 →
    IsIntegral (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω) →
    IsSeparable (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

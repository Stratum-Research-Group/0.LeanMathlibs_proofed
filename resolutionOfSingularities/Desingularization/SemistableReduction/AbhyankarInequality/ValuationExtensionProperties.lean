import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def IsTrivialOnBase : Prop := ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1

variable {k Ω} in
def MemClosure (F : IntermediateField k Ω) (a : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε

variable {k Ω} in
def IsTypeFourPoint (C : IntermediateField k Ω) (T : Ω) : Prop :=
  0 < LocalMonomialization.infDist w T C ∧ ∀ c ∈ C, w (T - c) ≠ LocalMonomialization.infDist w T C

def HenselizationIsImmediateIdempotent : Prop :=
  ∀ F : IntermediateField k Ω, (∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F) ∧
    (F : Set Ω) ⊆ Desingularization.henselization w F ∧
    (∀ L : IntermediateField k Ω, (L : Set Ω) ⊆ Desingularization.henselization w F → Desingularization.henselization w L ⊆ Desingularization.henselization w F) ∧
    (∀ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F →
      IsImmediate w F E ∧ Desingularization.henselization w E = E ∧ ∀ T, LocalMonomialization.infDist w T E = LocalMonomialization.infDist w T F)

def NewtonPolygonRootCount : Prop :=
  ∀ (G : Polynomial Ω) (ρ : ℝ≥0) (n : ℕ), G ≠ 0 → 0 < ρ →
    (∀ i, w (G.coeff i) * ρ ^ i ≤ w (G.coeff n) * ρ ^ n) →
    ((∀ i, n < i → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ ≤ ρ).card = n) ∧
    ((∀ i, i < n → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ < ρ).card = n)

def HenselizationIsConjugateIsometric : Prop := ∀ F E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F → IsConjugateIsometric w E

def ConjugateIsometricHenselianAndGoesUp : Prop :=
  ∀ F : IntermediateField k Ω, IsConjugateIsometric w F →
    Desingularization.henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → IsConjugateIsometric w L

def KrasnerLemma : Prop :=
  ∀ (F L : IntermediateField k Ω) (a b : Ω), F ≤ L → IsConjugateIsometric w L → IsSeparable F a → b ∈ L →
    (∀ a', aeval a' (minpoly F a) = 0 → a' ≠ a → w (a - b) < w (a - a')) → a ∈ L

def SeparableGeneratorApproxFromBase : Prop :=
  ∀ (l E : IntermediateField k Ω) (c : Ω) (ε : ℝ≥0), (E : Set Ω) = Desingularization.henselization w l → IsSeparable E c → 0 < ε →
    ∃ c' : Ω, w (c' - c) < ε ∧ IsSeparable l c' ∧ E ⊔ k⟮c'⟯ = E ⊔ k⟮c⟯ ∧
      (minpoly l c').map (algebraMap l Ω) = (minpoly E c').map (algebraMap E Ω)

def NewtonHenselPolynomial : Prop :=
  (∀ (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω),
    (∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ Desingularization.henselization w F →
    w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
    ∃ θ ∈ Desingularization.henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀)) ∧
  ∀ (G : Polynomial Ω) (θ θ' : Ω), (∀ i, w (G.coeff i) ≤ 1) → w θ ≤ 1 → G.eval θ = 0 → G.eval θ' = 0 →
    w (θ' - θ) < w ((derivative G).eval θ) → θ' = θ

def NewtonHenselSquareSystem : Prop :=
  ∀ (F : IntermediateField k Ω) (n : ℕ) (G : Fin n → MvPolynomial (Fin n) Ω) (X₀ : Fin n → Ω) (J : Ω),
    (∀ i d, (G i).coeff d ∈ Desingularization.henselization w F ∧ w ((G i).coeff d) ≤ 1) → (∀ j, X₀ j ∈ Desingularization.henselization w F ∧ w (X₀ j) ≤ 1) →
    J = Matrix.det (Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i))) →
    (∀ i, w (MvPolynomial.eval X₀ (G i)) < w J ^ 2) →
    ∃ X : Fin n → Ω, (∀ j, X j ∈ Desingularization.henselization w F) ∧ (∀ i, MvPolynomial.eval X (G i) = 0) ∧
      (∀ j, w (X j - X₀ j) < w J) ∧
      (∀ δ : ℝ≥0, (∀ i, w (MvPolynomial.eval X₀ (G i)) ≤ δ) → ∀ j, w (X j - X₀ j) * w J ≤ δ) ∧
      ∀ X' : Fin n → Ω, (∀ i, MvPolynomial.eval X' (G i) = 0) → (∀ j, w (X' j - X₀ j) < w J) → X' = X

def ExistsHenselianRootGenerator : Prop :=
  ∀ (F : IntermediateField k Ω) (s : Finset Ω), (↑s : Set Ω) ⊆ Desingularization.henselization w F →
    ∃ (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω), A.FG ∧ A ≤ F.toSubalgebra ∧ (∀ f ∈ A, w f ≤ 1) ∧
      IsHenselianRoot w A G θ₀ θ ∧ θ ∈ Desingularization.henselization w F ∧ G = (minpoly F θ).map (algebraMap F Ω) ∧
      ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯

def MemHenselizationOfFinitelyGenerated : Prop :=
  ∀ (F : IntermediateField k Ω), ∀ a ∈ Desingularization.henselization w F, ∃ s : Finset Ω, (↑s : Set Ω) ⊆ F ∧
    a ∈ Desingularization.henselization w (adjoin k (↑s : Set Ω))

def MemClosureOfIntegralOverClosure : Prop :=
  ∀ (C L : IntermediateField k Ω) (a : Ω), IsAlgClosed C → (∀ b ∈ L, MemClosure w C b) → IsIntegral L a →
    MemClosure w C a

def RatRankResTrdegImmediateAndMonotone : Prop :=
  ∀ l K : IntermediateField k Ω, l ≤ K →
    ((∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) → SameRatRankResTrdeg w l K) ∧
    (Algebra.EssFiniteType k K → Desingularization.rationalRank (Desingularization.restrict w l) ≤ Desingularization.rationalRank (Desingularization.restrict w K) ∧
      Desingularization.residueTrdeg k (Desingularization.restrict w l) ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K)) ∧
    (Algebra.EssFiniteType k K → SameRatRankResTrdeg w l K →
      ∀ a, IsIntegral K a → a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a)

def InfDistLeRootOfPPowApprox : Prop :=
  ∀ (E : IntermediateField k Ω) (T a : Ω) (j : ℕ), IsConjugateIsometric w E → a ∈ E →
    w (T ^ p ^ j - a) < LocalMonomialization.infDist w T E ^ p ^ j →
    (∀ i < j, ∀ b ∈ E, LocalMonomialization.infDist w T E ^ p ^ i ≤ w (T ^ p ^ i - b)) →
    ∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ E) → G.natDegree < p ^ j →
      ∀ τ, G.eval τ = 0 → LocalMonomialization.infDist w T E ≤ w (T - τ)

def PPowApproxFarFromPPowers : Prop :=
  ∀ (E : IntermediateField k Ω) (T a : Ω) (j : ℕ), w (T ^ p ^ j - a) < LocalMonomialization.infDist w T E ^ p ^ j → a ∈ E →
    (∀ i < j, ∀ b ∈ E, LocalMonomialization.infDist w T E ^ p ^ i ≤ w (T ^ p ^ i - b)) →
    ∀ b ∈ E, LocalMonomialization.infDist w T E ^ p ^ j ≤ w (a - b ^ p)

def DerivationExtendsToSeparable : Prop :=
  ∀ (K F : IntermediateField k Ω) (h : K ≤ F), (∀ a ∈ F, IsSeparable K a) →
    (∀ D : Derivation k K Ω, ∃ D' : Derivation k F Ω, ∀ a : K, D' ⟨a, h a.2⟩ = D a) ∧
    (∀ D₁ D₂ : Derivation k F Ω, (∀ a : K, D₁ ⟨a, h a.2⟩ = D₂ ⟨a, h a.2⟩) → D₁ = D₂) ∧
    ((F : Set Ω) ⊆ Desingularization.henselization w K → ∀ (D : Derivation k F Ω) (M : ℝ≥0),
      (∀ a : K, w (D ⟨a, h a.2⟩) ≤ M * w (a : Ω)) → ∀ a : F, w (D a) ≤ M * w (a : Ω))

def ExistsBoundedDerivationOnHenselizationAdjoin : Prop :=
  ∀ (C F : IntermediateField k Ω) (T : Ω), IsAlgClosed C → (F : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T⟯) →
    0 < LocalMonomialization.infDist w T C → ∃ D : Derivation k F Ω, (∀ a : F, (a : Ω) ∈ C → D a = 0) ∧
      (∀ a : F, (a : Ω) = T → D a = 1) ∧ (∀ a : F, D a ∈ F) ∧
      ∀ a : F, w (D a) * LocalMonomialization.infDist w T C ≤ w (a : Ω)

def SeparableOfDerivationNeZero : Prop :=
  ∀ (C F : IntermediateField k Ω) (D : Derivation k F Ω) (S T : F), IsAlgClosed C → C ≤ F →
    (∀ a : F, (a : Ω) ∈ C → D a = 0) → D S ≠ 0 →
    IsIntegral (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω) →
    IsSeparable (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω)

end Desingularization.SemistableReduction.ImmediateExtensions

import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

def perronTransform : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝ), LinearIndependent ℤ g → ∀ S : Finset (Fin r → ℤ),
    (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ b : Module.Basis (Fin r) ℤ (Fin r → ℤ), (∀ j, 0 < ∑ i, (b j i : ℝ) * g i) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a j

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def IsAbhyankar : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K →
    ((∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) →
    BddAbove {m | ∃ x : Fin m → K, IsValueIndependent k (restrict w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, IsResidueAlgIndependent k (restrict w K) W} ∧
    ((rationalRank k (restrict w K) + residueTranscendenceDegree k (restrict w K) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K

def LocalUniformizationTransfer : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) →
    LocalUniformizationAbove w K → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (w.comap (algebraMap k Ω)) (restrict w K)

variable {k Ω w} in
noncomputable def MonomialChart.base {K : IntermediateField k Ω} (C : MonomialChart w K) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) (insert C.x0 (Set.range C.parameter))

def StandardForm : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), AlgebraicIndependent k C.parameter ∧
    ∃ (θ : Ω) (G : Polynomial Ω), G.Monic ∧ (∀ i, G.coeff i ∈ C.base) ∧ G.eval θ = 0 ∧
      w ((derivative G).eval θ) = 1 ∧
      (∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ C.base) → F.eval θ = 0 →
        ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ C.base) ∧ F = G * Q) ∧
      (C.R : Set Ω) = valuationCenter w (C.base ⊔ Algebra.adjoin (valuationRing k w) {θ})

def ExistsMonomialChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K),
    (∀ f ∈ K, IsIntegral C.R f → f ∈ C.R) ∧ ∃ d, C.IsDual d

def IsToric : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.monomial ψ) → ∀ δ : ℝ≥0, δ < 1 →
    ∃ C' : MonomialChart w K, C.Dominates C' ∧ (∀ ψ ∈ Ψ, C'.HasCenterOn ψ) ∧ (∀ i, C.monomial (C'.x i)) ∧
      (∃ (e : Fin C.r ≃ Fin C'.r) (γ : Fin C.r → k) (γ₀ : k),
        (∀ i, γ i ≠ 0 ∧ w (algebraMap k Ω (γ i)) ≤ 1 ∧ C.x i = algebraMap k Ω (γ i) * C'.x (e i)) ∧
        γ₀ ≠ 0 ∧ w (algebraMap k Ω γ₀) ≤ 1 ∧ C.x0 = algebraMap k Ω γ₀ * C'.x0) ∧
      (∀ i, δ ≤ w (C'.x i)) ∧ δ ≤ w C'.x0 ∧
      Set.range C'.y = Set.range C.y ∧ Set.range C'.W = Set.range C.W

def LocalUniformizationOfDimensionOne : Prop :=
  ∀ K : IntermediateField k Ω, (∀ A₀, IsAffine w K A₀ →
    (∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ C : MonomialChart w K, C.HasDenominatorsOver A₀ ∧ ∀ ψ ∈ Ψ, C.monomial ψ) →
    LocalUniformizationAbove w K) ∧ (LocalUniformizationAbove w K → ∀ C₁ C₂ : MonomialChart w K, ∃ C : MonomialChart w K, C₁.Dominates C ∧ C₂.Dominates C)

def HenselizationIsImmediate : Prop :=
  ∀ F : IntermediateField k Ω,
    (∃ E : IntermediateField k Ω, (E : Set Ω) = henselization w F ∧ HasIsomorphicValueGroup w E ∧ IsImmediate w F E) ∧
    (HasIsomorphicValueGroup w F → henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → HasIsomorphicValueGroup w L) ∧
    (∀ (G : Polynomial Ω) (θ₀ : Ω), (∀ i, G.coeff i ∈ henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ henselization w F →
      w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
      ∃ θ ∈ henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀)) ∧
    (∀ s : Finset Ω, (↑s : Set Ω) ⊆ henselization w F → ∃ (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
      (∀ f ∈ A, f ∈ F) ∧ (∀ f ∈ A, w f ≤ 1) ∧ henselRoot w A G θ₀ θ ∧ ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯)

def IsHenselizationInvariant : Prop :=
  ∀ K K' : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → IsValuedFunctionFieldOverGround k (restrict w K') →
    henselization w K = henselization w K' → LocalUniformizationAbove w K → LocalUniformizationAbove w K'

def LocalUniformizationOfAlgebraic : Prop :=
  ∀ (E : IntermediateField k Ω) (T τ : Ω), HasIsomorphicValueGroup w E → IsIntegral E τ →
    (∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < dist w T E) →
    ∃ j : ℕ, 0 < j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧ ∃ a ∈ E, w (T ^ p ^ j - a) < dist w T E ^ p ^ j

def LocalUniformizationOfSeparable : Prop :=
  ∀ (E : IntermediateField k Ω) (z τ : Ω), z ^ p ∈ E → z ∉ E → IsIntegral E τ →
    (minpoly E τ).natDegree < p →
    dist w z E ≤ w (z - τ) ∧ ((∀ c ∈ E, w (z - c) ≠ dist w z E) → dist w z E < w (z - τ))

def LocalUniformizationOfRankOne : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (d : C.Index → Derivation k l Ω), C.IsDual d →
    ∀ (a : l) (δ : ℝ≥0), 0 < δ → (∀ c ∈ l, δ ≤ w ((a : Ω) - c ^ p)) → ∃ i, δ ≤ w (d i a)

def LocalUniformizationOfImmediate : Prop :=
  ∀ (K M Ms : IntermediateField k Ω) (T : Ω), Algebra.EssFiniteType k K → Algebra.EssFiniteType k M →
    (∀ a, a ∈ Ms ↔ IsSeparable M a) → (M : Set Ω) ⊆ henselization w K → T ∈ henselization w K →
    (K : Set Ω) ⊆ henselization w (Ms ⊔ k⟮T⟯) →
    ∃ l : IntermediateField k Ω, M ≤ l ∧ l ≤ Ms ∧ Algebra.EssFiniteType k l ∧
      henselization w (l ⊔ k⟮T⟯) = henselization w K

end Desingularization.SemistableReduction.RegularModels.LocalUniformization

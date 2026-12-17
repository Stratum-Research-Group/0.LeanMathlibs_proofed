import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ValuationInvariants
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsBroad : Prop := ∀ D : Derivation k K K, ∃ C : ℝ≥0, ∀ g, v (D g) ≤ C * v g

noncomputable def monomial {n N : ℕ} (τ : Fin n → K) (I : Fin n → Fin N) : K := ∏ i, τ i ^ (I i : ℕ)

def IsAdaptedBasis (p : ℕ) {n : ℕ} (τ : Fin n → K) (c : ℝ≥0) : Prop :=
  (∀ a : (Fin n → Fin p) → K, ∑ I, monomial τ I * a I ^ p = 0 → a = 0) ∧
  ∀ g : K, ∃ a : (Fin n → Fin p) → K, g = ∑ I, monomial τ I * a I ^ p ∧
    ∀ I, v (monomial τ I * a I ^ p) ≤ c * v g

def IsSeparatingBasis {n : ℕ} (τ : Fin n → K) : Prop :=
  AlgebraicIndependent k τ ∧ ∀ g : K, IsSeparable (adjoin k (Set.range τ)) g

variable {k}

noncomputable def coeffMap (θ : K →ₐ[k] PowerSeries K) (m : ℕ) (g : K) : K := PowerSeries.coeff m (θ g)

structure IsFamily (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, coeffMap θ 0 g = g
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeffMap θ m g) * Λ ^ m < v g
  grp : ∃ c : ℝ≥0, c < 1 ∧ ∀ g l m,
    v (coeffMap θ m (coeffMap θ l g) - ((m + l).choose l : K) * coeffMap θ (m + l) g) * Λ ^ (m + l) ≤ c * v g
  exits : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ v g ≤ v (coeffMap θ m g) * Λ₁ ^ m
  top : ∀ c : ℝ≥0, c < 1 → ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ c * v g < v (coeffMap θ m g) * Λ ^ m

variable (k)

def PolynomialAction : Prop :=
  ∃ (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0), IsFamily v θ Λ ∧
    (∀ g, Filter.Tendsto (fun m => v (coeffMap θ m g) * Λ ^ m) Filter.atTop (nhds 0)) ∧
    ∃ (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ ∧ ∀ i, ∃ N, ∀ m, N < m → coeffMap θ m (τ i) = 0

def ActionOver : Prop :=
  ∃ (θ : K →ₐ[k] PowerSeries K) (Λ Λ' : ℝ≥0) (A : Subalgebra k K), IsFamily v θ Λ ∧ Λ < Λ' ∧ A.FG ∧
    (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧ (∀ g ∈ A, ∀ m, coeffMap θ m g ∈ A) ∧
    ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeffMap θ m (coeffMap θ l g)) * Λ' ^ (m + l) ≤ C

end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsAdaptedBasis : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Algebra.EssFiniteType k K →
    IsBroad k v → ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (τ : Fin n → K), IsAdaptedBasis v p τ c ∧ IsSeparatingBasis k τ

def TaylorExpansion : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ →
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) ∧
      ∀ (v : Valuation K ℝ≥0) (c : ℝ≥0), 1 ≤ c → IsAdaptedBasis v p τ c → ∀ g (I : Fin n →₀ ℕ),
        v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

def PolynomialOver : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → PolynomialAction k v → ActionOver k v

variable (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ImmediatePositivity : Prop :=
  ∀ (F : IntermediateField k Ω) (z : Ω), IsValuedFunctionFieldOverGround k (restrict w F) → z ∉ F → z ^ p ∈ F →
    LocalUniformization.IsImmediate w F (F ⊔ k⟮z⟯) → IsValuedFunctionFieldOverGround k (restrict w (F ⊔ k⟮z⟯)) ∧ LocalUniformization.HasPositiveCorank w (F ⊔ k⟮z⟯)

def Thin : Prop :=
  ∀ L : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w L) → ¬ IsBroad k (restrict w L) →
    ∃ l T, IsTerminal w L l T

def Slice : Prop :=
  ∀ L : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w L) → IsBroad k (restrict w L) → ActionOver k (restrict w L) →
    ∃ l T, IsTerminal w L l T

def Block : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    ((rationalRank k v + residueTranscendenceDegree k v : ℕ) : Cardinal.{u}) < Algebra.trdeg k K → PolynomialAction k v

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

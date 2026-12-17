import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def HasBoundedDerivations : Prop := ∀ D : Derivation k K K, ∃ C : ℝ≥0, ∀ g, v (D g) ≤ C * v g

noncomputable def basisMonomial {n N : ℕ} (τ : Fin n → K) (I : Fin n → Fin N) : K := ∏ i, τ i ^ (I i : ℕ)

def IsAlmostOrthogonalPBasis (p : ℕ) {n : ℕ} (τ : Fin n → K) (c : ℝ≥0) : Prop :=
  (∀ a : (Fin n → Fin p) → K, ∑ I, basisMonomial τ I * a I ^ p = 0 → a = 0) ∧
  ∀ g : K, ∃ a : (Fin n → Fin p) → K, g = ∑ I, basisMonomial τ I * a I ^ p ∧
    ∀ I, v (basisMonomial τ I * a I ^ p) ≤ c * v g

def IsSeparatingTranscendenceBasis {n : ℕ} (τ : Fin n → K) : Prop :=
  AlgebraicIndependent k τ ∧ ∀ g : K, IsSeparable (adjoin k (Set.range τ)) g

variable {k}

noncomputable def familyCoeff (θ : K →ₐ[k] PowerSeries K) (m : ℕ) (g : K) : K := PowerSeries.coeff m (θ g)

structure IsFamilyWithRadius (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, familyCoeff θ 0 g = g
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (familyCoeff θ m g) * Λ ^ m < v g
  grp : ∃ c : ℝ≥0, c < 1 ∧ ∀ g l m,
    v (familyCoeff θ m (familyCoeff θ l g) - ((m + l).choose l : K) * familyCoeff θ (m + l) g) * Λ ^ (m + l) ≤ c * v g
  exits : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ v g ≤ v (familyCoeff θ m g) * Λ₁ ^ m

variable (k)

def HasPolynomialFamily : Prop :=
  ∃ (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0), IsFamilyWithRadius v θ Λ ∧
    (∀ g, Filter.Tendsto (fun m => v (familyCoeff θ m g) * Λ ^ m) Filter.atTop (nhds 0)) ∧
    ∃ (n : ℕ) (τ : Fin n → K), IsSeparatingTranscendenceBasis k τ ∧ ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0

def HasOverconvergentFamily : Prop :=
  ∃ (θ : K →ₐ[k] PowerSeries K) (Λ Λ' : ℝ≥0) (A : Subalgebra k K), IsFamilyWithRadius v θ Λ ∧ Λ < Λ' ∧ A.FG ∧
    (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧ (∀ g ∈ A, ∀ m, familyCoeff θ m g ∈ A) ∧
    ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (familyCoeff θ m (familyCoeff θ l g)) * Λ' ^ (m + l) ≤ C

end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsAlmostOrthogonalPBasis : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Algebra.EssFiniteType k K →
    HasBoundedDerivations k v → ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (τ : Fin n → K), IsAlmostOrthogonalPBasis v p τ c ∧ IsSeparatingTranscendenceBasis k τ

def ExistsTaylorMapWithHasseBound : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (n : ℕ) (τ : Fin n → K), IsSeparatingTranscendenceBasis k τ →
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) ∧
      ∀ (v : Valuation K ℝ≥0) (c : ℝ≥0), 1 ≤ c → IsAlmostOrthogonalPBasis v p τ c → ∀ g (I : Fin n →₀ ℕ),
        v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

def HasOverconvergentFamilyOfHasPolynomialFamily : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasPolynomialFamily k v → HasOverconvergentFamily k v

variable (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def PosCorankOfImmediateRadicialStep : Prop :=
  ∀ (F : IntermediateField k Ω) (z : Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w F) → z ∉ F → z ^ p ∈ F →
    LocalMonomialization.IsImmediate w F (F ⊔ k⟮z⟯) → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w (F ⊔ k⟮z⟯)) ∧ LocalMonomialization.HasPosCorank w (F ⊔ k⟮z⟯)

def ExistsTerminalOfUnboundedDerivation : Prop :=
  ∀ L : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L) → ¬ HasBoundedDerivations k (Desingularization.restrict w L) →
    ∃ l T, Desingularization.IsTerminalPresentation w L l T

def ExistsTerminalOfBoundedDerivationsOverconvergent : Prop :=
  ∀ L : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L) → HasBoundedDerivations k (Desingularization.restrict w L) → HasOverconvergentFamily k (Desingularization.restrict w L) →
    ∃ l T, Desingularization.IsTerminalPresentation w L l T

def HasPolynomialFamilyOfNotAbhyankar : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v →
    ((Desingularization.rationalRank v + Desingularization.residueTrdeg k v : ℕ) : Cardinal.{u}) < Algebra.trdeg k K → HasPolynomialFamily k v

end Desingularization.SemistableReduction.AlgClosedValuedFields

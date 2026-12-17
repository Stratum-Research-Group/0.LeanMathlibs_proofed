import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalMonomialization.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

def IsPBasis {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → K) : Prop :=
  ∀ f : K, ∃! a : (ι → Fin (ringExpChar K)) → K, f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ ringExpChar K

def HasFinitePBasis (K : Type u) [Field K] : Prop := ∃ (n : ℕ) (τ : Fin n → K), IsPBasis τ

def IsPFiniteValued (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) ∧ HasFinitePBasis K ∧ ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def HasBoundedDerivations : Prop := ∀ D : Derivation k K K, ∃ C : ℝ≥0, ∀ g, v (D g) ≤ C * v g

noncomputable def evalMonomial {n N : ℕ} (τ : Fin n → K) (I : Fin n → Fin N) : K := ∏ i, τ i ^ (I i : ℕ)

def IsOrthoPBasis (p : ℕ) {n : ℕ} (τ : Fin n → K) (c : ℝ≥0) : Prop :=
  (∀ a : (Fin n → Fin p) → K, ∑ I, evalMonomial τ I * a I ^ p = 0 → a = 0) ∧
  ∀ g : K, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p ∧
    ∀ I, v (evalMonomial τ I * a I ^ p) ≤ c * v g

def IsSeparatingBasis (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K) : Prop :=
  IsPBasis τ

variable {k}

noncomputable def familyCoeff (θ : K →ₐ[k] PowerSeries K) (m : ℕ) (g : K) : K := PowerSeries.coeff m (θ g)

structure IsConvergentFamily (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, familyCoeff θ 0 g = g
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (familyCoeff θ m g) * Λ ^ m < v g
  grp : ∃ c : ℝ≥0, c < 1 ∧ ∀ g l m,
    v (familyCoeff θ m (familyCoeff θ l g) - ((m + l).choose l : K) * familyCoeff θ (m + l) g) * Λ ^ (m + l) ≤ c * v g
  exits : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ v g ≤ v (familyCoeff θ m g) * Λ₁ ^ m

variable (k)

def PolynomialAction : Prop :=
  ∃ (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0), IsConvergentFamily v θ Λ ∧
    (∀ g, Filter.Tendsto (fun m => v (familyCoeff θ m g) * Λ ^ m) Filter.atTop (nhds 0)) ∧
    ∃ (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ ∧ ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0

end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsOrthoPBasisOfThick : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), HasFinitePBasis K →
    HasBoundedDerivations k v → ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (τ : Fin n → K), IsOrthoPBasis v p τ c ∧ IsSeparatingBasis k τ

def TaylorMapBound : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ →
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) ∧
      ∀ (v : Valuation K ℝ≥0) (c : ℝ≥0), 1 ≤ c → IsOrthoPBasis v p τ c → ∀ g (I : Fin n →₀ ℕ),
        v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

end Desingularization.LogResolution.AlgClosedValuedFields

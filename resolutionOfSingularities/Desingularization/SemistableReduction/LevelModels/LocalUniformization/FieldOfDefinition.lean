import Mathlib

noncomputable section

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations

class DiscretelyValuedBaseSubfield {k : Type u} [Field k] (vk : Valuation k NNReal) where
  E₀ : Subfield k
  alg : ∀ x : k, IsAlgebraic E₀ x
  ϖ₀ : k
  mem : ϖ₀ ∈ E₀
  ne : ϖ₀ ≠ 0
  lt : vk ϖ₀ < 1
  unif : ∀ x ∈ E₀, vk x < 1 → ∃ y ∈ E₀, vk y ≤ 1 ∧ x = ϖ₀ * y

instance instCoeAlgHom {k : Type u} [Field k] {vk : Valuation k NNReal} {A B : Type u} [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] : Coe (A →ₐ[k] B) (A →ₐ[vk.integer] B) :=
  ⟨fun i => i.restrictScalars vk.integer⟩

structure IsFieldOfDefinition {k : Type u} [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    (K₀ : Subfield K) : Prop where
  fg : ∃ S : Finset K, K₀ = Subfield.closure (algebraMap k K '' (DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪ (S : Set K))
  gen : Subfield.closure ((K₀ : Set K) ∪ Set.range (algebraMap k K)) = ⊤
  ld : ∀ (n : ℕ) (x : Fin n → K) (c : Fin n → k), (∀ i, x i ∈ K₀) → c ≠ 0 → ∑ i, c i • x i = 0 →
    ∃ c' : Fin n → k, (∀ i, algebraMap k K (c' i) ∈ K₀) ∧ c' ≠ 0 ∧ ∑ i, c' i • x i = 0

def HasCoeffsInFieldOfDefinition {k : Type u} [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}
    (F : MvPowerSeries σ K) : Prop := ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ ∀ d, MvPowerSeries.coeff d F ∈ K₀

def MapsFieldOfDefinitionToPowerSeries {k : Type u} [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}
    (τ : K → MvPowerSeries σ K) : Prop :=
  ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ ∀ f ∈ K₀, ∀ d, MvPowerSeries.coeff d (τ f) ∈ K₀

def IsPrimitive {k : Type u} [Field k] (vk : Valuation k NNReal) {σ : Type} (p : MvPolynomial σ k) : Prop :=
  (∀ m, vk (p.coeff m) ≤ 1) ∧ ∃ m, vk (p.coeff m) = 1

end Desingularization.SemistableReduction.TerminalPresentations

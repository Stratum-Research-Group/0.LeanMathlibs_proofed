import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0)

noncomputable def gaussNorm (g : K) : ℝ≥0 := ⨆ m, v (familyCoeff θ m g) * ρ ^ m

def IsIndexZero (g : K) : Prop := g ≠ 0 ∧ ∀ m, 0 < m → v (familyCoeff θ m g) * ρ ^ m < v g

structure IsConvergentStableFamily (A : Subalgebra k K) (c : ℝ≥0) : Prop where
  pos : 0 < ρ
  lt : c < 1
  const : ∀ g, familyCoeff θ 0 g = g
  irr : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j
  conv : ∀ g ∈ A, Filter.Tendsto (fun m => v (familyCoeff θ m g) * ρ ^ m) Filter.atTop (nhds 0)
  stab : ∀ g ∈ A, ∀ l, familyCoeff θ l g ∈ A
  unit : ∀ g ∈ A, IsIndexZero v θ ρ g → g⁻¹ ∈ A
  characterDegree : ∀ g ∈ A, ∀ l m,
    v (familyCoeff θ m (familyCoeff θ l g) - ((m + l).choose l : K) * familyCoeff θ (m + l) g) * ρ ^ (m + l) ≤ c * gaussNorm v θ ρ g
  nontriv : ∃ g ∈ A, g ≠ 0 ∧ ¬ IsIndexZero v θ ρ g

def HasBoundedDualDerivations (A : Subalgebra k K) : Prop :=
  Algebra.EssFiniteType k A ∧ (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧
  ∃ (n : ℕ) (τ : Fin n → A) (d : Fin n → A → A) (C : ℝ≥0),
    (∀ g : A, KaehlerDifferential.D k A g = ∑ j, d j g • KaehlerDifferential.D k A (τ j)) ∧
    ∀ j (g : A), gaussNorm v θ ρ (d j g : K) ≤ C * gaussNorm v θ ρ (g : K)

def IsWeierstrassDivisor (A : Subalgebra k K) (W : K) : Prop :=
  W ∈ A ∧ (∃ q, 0 < q ∧ ∀ m, m ≠ q → v (familyCoeff θ m W) * ρ ^ m < v (familyCoeff θ q W) * ρ ^ q) ∧
  ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
    (gaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

end

variable (k : Type u) [Field k]

def ExistsConvergentStableFamily : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v → HasOverconvergentFamily k v →
    ∀ S : Finset K, 0 ∉ S → ∃ (θ : K →ₐ[k] PowerSeries K) (ρ c : ℝ≥0) (A : Subalgebra k K),
      IsConvergentStableFamily v θ ρ A c ∧ HasBoundedDualDerivations v θ ρ A ∧ ∀ s ∈ S, s ∈ A ∧ IsIndexZero v θ ρ s

def ExistsWeierstrassDivisor : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (θ : K →ₐ[k] PowerSeries K)
    (ρ c : ℝ≥0) (A : Subalgebra k K), IsConvergentStableFamily v θ ρ A c → ∃ W, IsWeierstrassDivisor v θ ρ A W

variable (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsCoefficientField : Prop :=
  ∀ L : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L) → HasBoundedDerivations k (Desingularization.restrict w L) →
    ∀ (θ : L →ₐ[k] PowerSeries L) (ρ c : ℝ≥0) (A : Subalgebra k L) (W : L),
      IsConvergentStableFamily (Desingularization.restrict w L) θ ρ A c → HasBoundedDualDerivations (Desingularization.restrict w L) θ ρ A → IsWeierstrassDivisor (Desingularization.restrict w L) θ ρ A W →
      ∃ l : IntermediateField k Ω, Algebra.EssFiniteType k l ∧
        Algebra.trdeg k l + 1 = Algebra.trdeg k L ∧ Desingularization.henselization w (l ⊔ k⟮(W : Ω)⟯) = Desingularization.henselization w L ∧
        (l : Set Ω) ⊆ Desingularization.henselization w L ∧
        ∀ s ∈ A, IsIndexZero (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)

def ExistsFinsetDeterminingRanks : Prop :=
  ∀ L : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L) → ∃ S : Finset L, 0 ∉ S ∧
    ∀ l : IntermediateField k Ω, (l : Set Ω) ⊆ Desingularization.henselization w L →
      (∀ s ∈ S, ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) → LocalMonomialization.SameRatRankResTrdeg w l L

def ExistsIsometricEmbeddingAlgClosed : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0),
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (f : K →ₐ[k] Ω), ∀ a, w (f a) = v a

end Desingularization.SemistableReduction.AlgClosedValuedFields

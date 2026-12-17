import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0)

noncomputable def generator (g : K) : ℝ≥0 := ⨆ m, v (coeffMap θ m g) * ρ ^ m

def initialIndex (g : K) : Prop := g ≠ 0 ∧ ∀ m, 0 < m → v (coeffMap θ m g) * ρ ^ m < v g

structure IsAlmostIterativeSubalgebra (A : Subalgebra k K) (c : ℝ≥0) : Prop where
  pos : 0 < ρ
  lt : c < 1
  const : ∀ g, coeffMap θ 0 g = g
  irr : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j
  conv : ∀ g ∈ A, Filter.Tendsto (fun m => v (coeffMap θ m g) * ρ ^ m) Filter.atTop (nhds 0)
  stab : ∀ g ∈ A, ∀ l, coeffMap θ l g ∈ A
  unit : ∀ g ∈ A, initialIndex v θ ρ g → g⁻¹ ∈ A
  characterDegree : ∀ g ∈ A, ∀ l m,
    v (coeffMap θ m (coeffMap θ l g) - ((m + l).choose l : K) * coeffMap θ (m + l) g) * ρ ^ (m + l) ≤ c * generator v θ ρ g
  nontriv : ∃ g ∈ A, g ≠ 0 ∧ ¬ initialIndex v θ ρ g

def DerivationData (A : Subalgebra k K) : Prop :=
  Algebra.EssFiniteType k A ∧ (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧
  ∃ (n : ℕ) (τ : Fin n → A) (d : Fin n → A → A) (C : ℝ≥0),
    (∀ g : A, KaehlerDifferential.D k A g = ∑ j, d j g • KaehlerDifferential.D k A (τ j)) ∧
    ∀ j (g : A), generator v θ ρ (d j g : K) ≤ C * generator v θ ρ (g : K)

def DivisibilityData (A : Subalgebra k K) (W : K) : Prop :=
  W ∈ A ∧ (∃ q, 0 < q ∧ ∀ m, m ≠ q → v (coeffMap θ m W) * ρ ^ m < v (coeffMap θ q W) * ρ ^ q) ∧
  ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, generator v θ ρ (W * x) ≤ generator v θ ρ g ∧
    (generator v θ ρ (g - W * x) ≤ ε ∨ initialIndex v θ ρ (g - W * x))

end

variable (k : Type u) [Field k]

def ExistsAlmostIterativeSubalgebra : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v → ActionOver k v →
    ∀ S : Finset K, 0 ∉ S → ∃ (θ : K →ₐ[k] PowerSeries K) (ρ c : ℝ≥0) (A : Subalgebra k K),
      IsAlmostIterativeSubalgebra v θ ρ A c ∧ DerivationData v θ ρ A ∧ ∀ s ∈ S, s ∈ A ∧ initialIndex v θ ρ s

def Divisibility : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (θ : K →ₐ[k] PowerSeries K)
    (ρ c : ℝ≥0) (A : Subalgebra k K), IsAlmostIterativeSubalgebra v θ ρ A c → ∃ W, DivisibilityData v θ ρ A W

variable (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def CoefficientCondition : Prop :=
  ∀ L : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w L) → IsBroad k (restrict w L) →
    ∀ (θ : L →ₐ[k] PowerSeries L) (ρ c : ℝ≥0) (A : Subalgebra k L) (W : L),
      IsAlmostIterativeSubalgebra (restrict w L) θ ρ A c → DerivationData (restrict w L) θ ρ A → DivisibilityData (restrict w L) θ ρ A W →
      ∃ l : IntermediateField k Ω, Algebra.EssFiniteType k l ∧
        Algebra.trdeg k l + 1 = Algebra.trdeg k L ∧ henselization w (l ⊔ k⟮(W : Ω)⟯) = henselization w L ∧
        (l : Set Ω) ⊆ henselization w L ∧
        ∀ s ∈ A, initialIndex (restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)

def ResidueGluing : Prop :=
  ∀ L : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w L) → ∃ S : Finset L, 0 ∉ S ∧
    ∀ l : IntermediateField k Ω, (l : Set Ω) ⊆ henselization w L →
      (∀ s ∈ S, ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) → LocalUniformization.HasSameRationalRankAndResidueTranscendenceDegree w l L

def ambientEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0),
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (f : K →ₐ[k] Ω), ∀ a, w (f a) = v a

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

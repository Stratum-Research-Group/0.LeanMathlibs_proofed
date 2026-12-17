import Desingularization.LogResolution.UniformizationStates.PolynomialActions
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0)

noncomputable def gaussNorm (g : K) : ℝ≥0 := ⨆ m, v (familyCoeff θ m g) * ρ ^ m

def IsIndexZero (g : K) : Prop := g ≠ 0 ∧ ∀ m, 0 < m → v (familyCoeff θ m g) * ρ ^ m < v g

structure AlmostIterativeTaylorExpansion (A : Subalgebra k K) (c : ℝ≥0) : Prop where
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

def IsDivisionData (A : Subalgebra k K) (W : K) : Prop :=
  W ∈ A ∧ (∃ q, 0 < q ∧ ∀ m, m ≠ q → v (familyCoeff θ m W) * ρ ^ m < v (familyCoeff θ q W) * ρ ^ q) ∧
  ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
    (gaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

end

variable (k : Type u) [Field k]

def ExistsDivisionData : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (θ : K →ₐ[k] PowerSeries K)
    (ρ c : ℝ≥0) (A : Subalgebra k K), AlmostIterativeTaylorExpansion v θ ρ A c → ∃ W, IsDivisionData v θ ρ A W

def ExistsAlgClosedIsometricEmbedding : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0),
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (f : K →ₐ[k] Ω), ∀ a, w (f a) = v a

end Desingularization.LogResolution.AlgClosedValuedFields

import Desingularization.LocalUniformization.PerfectBaseField
import Mathlib

open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal

universe u
namespace Desingularization

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsRankOneFunctionFieldValuation : Prop :=
  Algebra.EssFiniteType k K ∧ (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) ∧
    ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

variable {k}

def IsRegularLocalModel (R : Subalgebra k K) {m : ℕ} (z : Fin m → R) : Prop :=
  ∃ _ : IsRegularLocalRing R, Algebra.EssFiniteType k R ∧ IsFractionRing R K ∧
    (∀ x : R, v x ≤ 1) ∧ (∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ v x < 1) ∧
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m

def IsUnitTimesMonomial (R : Subalgebra k K) {m : ℕ} (x : Fin m → R) (ψ : K) : Prop :=
  ∃ (e : Rˣ) (a : Fin m → ℤ), ψ = ((e : R) : K) * ∏ i, ((x i : R) : K) ^ a i

end

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def MultiplicativelyIndependentValues {m : ℕ} (x : Fin m → K) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ a : Fin m → ℤ, ∏ i, v (x i) ^ a i = 1 → a = 0

def AlgebraicIndependentResidues {m : ℕ} (W : Fin m → K) : Prop :=
  ∀ P : MvPolynomial (Fin m) k, P ≠ 0 → v (MvPolynomial.aeval W P) = 1

noncomputable def rationalRank : ℕ := sSup {m | ∃ x : Fin m → K, MultiplicativelyIndependentValues v x}

noncomputable def residueTrdeg : ℕ := sSup {m | ∃ W : Fin m → K, AlgebraicIndependentResidues k v W}

variable {k}

def IsValuationChart (R : Subalgebra k K) (x : Fin (rationalRank v) → R) : Prop :=
  (∃ (c : ℕ) (y : Fin c → R), IsRegularLocalModel v R (Fin.append x y)) ∧
    MultiplicativelyIndependentValues v (fun i => (x i : K)) ∧
    ∃ W : Fin (residueTrdeg k v) → R, AlgebraicIndependentResidues k v (fun i => (W i : K))

def IsLocalizationOfMonomialQuotientAlgebra (A R : Subalgebra k K) {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ (s : Finset K) (b : K), (∀ a ∈ s, a ∈ A) ∧ b ∈ A ∧ IsUnitTimesMonomial R x b ∧
    let B := A ⊔ Algebra.adjoin k ((fun a => a / b) '' (s : Set K))
    (∀ f ∈ B, v f ≤ 1) ∧ ∀ f : K, f ∈ R ↔ ∃ g ∈ B, ∃ h ∈ B, v h = 1 ∧ f = g / h

variable (k)

def MonomialChartUniformization : Prop :=
  ∀ A : Subalgebra k K, A.FG → IsFractionRing A K → (∀ f ∈ A, v f ≤ 1) →
    ∀ Ψ : Finset K, 0 ∉ Ψ → ∃ (R : Subalgebra k K) (x : Fin (rationalRank v) → R),
      IsValuationChart v R x ∧ A ≤ R ∧ IsLocalizationOfMonomialQuotientAlgebra v A R x ∧ ∀ ψ ∈ Ψ, IsUnitTimesMonomial R x ψ ∧ (v ψ ≤ 1 → ψ ∈ R)

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def restrict (F : IntermediateField k Ω) : Valuation F ℝ≥0 := w.comap (algebraMap F Ω)

def henselization (F : IntermediateField k Ω) : Set Ω :=
  {a | IsSeparable F a ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε}

def IsTerminalPresentation (L l : IntermediateField k Ω) (T : Ω) : Prop :=
  Algebra.EssFiniteType k l ∧ Algebra.trdeg k l + 1 = Algebra.trdeg k L ∧
    henselization w (l ⊔ k⟮T⟯) = henselization w L ∧
    rationalRank (restrict w l) = rationalRank (restrict w L) ∧ residueTrdeg k (restrict w l) = residueTrdeg k (restrict w L)

end

end Desingularization

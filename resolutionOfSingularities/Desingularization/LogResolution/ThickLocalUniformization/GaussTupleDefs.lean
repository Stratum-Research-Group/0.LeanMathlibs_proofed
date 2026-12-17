import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

def IsGaussTuple (K : Type u) {K' : Type u} [Field K] [Field K'] [Algebra K K'] (v : Valuation K' ℝ≥0) {N : ℕ}
    (a : Fin N → K') (r : Fin N → ℝ≥0) : Prop :=
  (∀ i, v (a i) = r i) ∧ ∀ (P : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    v (algebraMap K K' (P.coeff d)) * ∏ i, r i ^ d i ≤ v (MvPolynomial.aeval a P)

def IsPBasisAppendAndThickIffOfGauss : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K' : Type u) [Field K] [Field K'] [CharP K' p] [Algebra K K'] (v : Valuation K' ℝ≥0)
    (N : ℕ) (a : Fin N → K') (r : Fin N → ℝ≥0), (∀ i, 0 < r i) → IsGaussTuple K v a r →
    IntermediateField.adjoin K (Set.range a) = ⊤ → ∀ (D : ℕ) (t : Fin D → K), IsPBasis p t →
    IsPBasis p (Fin.append (fun i => algebraMap K K' (t i)) a) ∧
      (IsThick p (v.comap (algebraMap K K')) ↔ IsThick p v)

def ExistsFGClosedUnderComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ K : Type u) [Field κ] [CharP κ p] [Field K] [CharP K p] [Algebra κ K], IsFFinite κ p →
    ∀ (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (r : ℕ) (σ : Fin r → ι)
      (A R : Subalgebra κ K), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t → (∀ i, t i ∈ R) → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set K) t →
      (∀ f ∈ R, v f ≤ 1) → (∀ f ∈ R, v f = 1 → f⁻¹ ∈ R) → (∀ i, v (t (σ i)) < 1) →
      A.FG → (∀ f : K, ∃ g ∈ A, ∃ h ∈ A, f = g / h) → A ≤ R →
      (∀ f ∈ R, ∃ b ∈ A, (∃ e ∈ R, v e = 1 ∧ ∃ α : Fin r → ℤ, b = e * ∏ i, t (σ i) ^ α i) ∧ f * b ∈ A) →
      ∃ A' : Subalgebra κ K, A'.FG ∧ A ≤ A' ∧ A' ≤ R ∧ (∀ i, t i ∈ A') ∧ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (A' : Set K) t ∧
        ∀ f, f ∈ R ↔ ∃ g ∈ A', ∃ h ∈ A', v h = 1 ∧ f = g / h

end Desingularization.LogResolution.ThickLocalUniformization

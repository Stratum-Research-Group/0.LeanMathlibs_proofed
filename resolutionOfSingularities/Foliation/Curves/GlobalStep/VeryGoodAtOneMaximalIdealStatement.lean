import Foliation.Curves.GlobalStep.VeryGoodPointStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

def KummerVeryGoodDataAt {k K : Type u} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (l fπ : K) {r' : ℕ}
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] (n : Fin r' → L) (a : Fin r' → ℕ) (c0 : Fin r' → ℤ)
    (Ot : Subalgebra k L) (M : Ideal Ot) : Prop :=
  M.IsMaximal ∧
  (∃ u : L, u ≠ 0 ∧ u ∈ localizationAt Ot M ∧ u⁻¹ ∈ localizationAt Ot M ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i) ∧
  IsRegularLocalRing (localizationAt Ot M) ∧
  (∀ i, n i ∈ localizationAt Ot M ∧ IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i)) ∧
  (∀ c : Fin r' → L, (∀ i, c i ∈ localizationAt Ot M) → (∑ i, c i * n i) ∈ maximalIdealSqSet (localizationAt Ot M) →
    ∀ i, IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (c i)) ∧
  ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) →
    let θ : L → L := fun x => (∏ i, n i ^ c0 i)⁻¹ * δ x
    (∀ s ∈ localizationAt Ot M, θ s ∈ localizationAt Ot M) ∧ (∀ i, ∃ c ∈ localizationAt Ot M, θ (n i) = n i * c) ∧
    IsLogCanonicalAt k (localizationAt Ot M) θ

def VeryGoodOfDataAtOneMaximalIdeal : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (y R₀ : Subalgebra k K) (l fπ : K),
    IsNormalVariety W → y ∈ W → R₀ ∈ X → Dominates y R₀ → IsLocalGeneratorAt k D R₀ l → fπ ≠ 0 → pullback X (nonGoodLocusIdeal D X) y = spanIn y {fπ} →
    ∀ (r' m : ℕ) (G : Fin r' → K), 0 < r' → 0 < m → (∀ i, G i ∈ y) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) →
    ∀ (Ot : Subalgebra k L),
      (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} →
    (∃ M : Ideal Ot, KummerVeryGoodDataAt D l fπ n a c0 Ot M) →
      IsVeryGood D X W y

end Foliation.Curves.GlobalStep

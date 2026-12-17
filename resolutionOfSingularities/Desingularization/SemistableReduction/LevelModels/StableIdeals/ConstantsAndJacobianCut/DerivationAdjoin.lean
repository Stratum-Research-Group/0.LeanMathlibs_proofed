import Mathlib
namespace Desingularization.SemistableReduction.LevelSubrings.DerivationAdjoin

universe u

variable {R₀ S₀ K : Type u} [CommRing R₀] [CommRing S₀] [Field K] [Algebra R₀ K] [Algebra S₀ K]

theorem mem_and_derivation_mem_of_mem_adjoin (D : Derivation S₀ K K) (h0 : ∀ r : R₀, D (algebraMap R₀ K r) = 0) {s : Set K} {B : Subalgebra R₀ K}
    (hs : ∀ x ∈ s, x ∈ B ∧ D x ∈ B) : ∀ x ∈ Algebra.adjoin R₀ s, x ∈ B ∧ D x ∈ B := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact ⟨B.algebraMap_mem r, by rw [h0]; exact B.zero_mem⟩
  | add x y _ _ a b => exact ⟨B.add_mem a.1 b.1, by rw [map_add]; exact B.add_mem a.2 b.2⟩
  | mul x y _ _ a b =>
    refine ⟨B.mul_mem a.1 b.1, ?_⟩
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem a.1 b.2) (B.mul_mem b.1 a.2)

theorem derivation_inv_mem (D : Derivation S₀ K K) {B : Subalgebra R₀ K} {b : K} (hbi : b⁻¹ ∈ B) (hDb : D b ∈ B) : D b⁻¹ ∈ B := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  exact B.mul_mem (B.neg_mem (B.pow_mem hbi 2)) hDb

theorem derivation_div_mem (D : Derivation S₀ K K) {B : Subalgebra R₀ K} {a b : K} (ha : a ∈ B) (hbi : b⁻¹ ∈ B)
    (hDa : D a ∈ B) (hDb : D b ∈ B) : D (a / b) ∈ B := by
  rw [div_eq_mul_inv, D.leibniz, smul_eq_mul, smul_eq_mul]
  exact B.add_mem (B.mul_mem ha (derivation_inv_mem D hbi hDb)) (B.mul_mem hbi hDa)

end Desingularization.SemistableReduction.LevelSubrings.DerivationAdjoin

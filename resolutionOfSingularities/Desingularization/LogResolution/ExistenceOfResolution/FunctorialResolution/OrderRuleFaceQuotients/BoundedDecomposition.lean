import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.FiniteGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.FaceElements
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.BoundedDecomposition
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.exists_bounded_decomposition {M : Type u} [CommMonoid M] (hM : Monoid.FG M) (c : M) (Y : Finset M) :
    ∃ D : ℕ, ∀ u : M →* Multiplicative ℕ, ∃ u₁ w : M →* Multiplicative ℕ, u = u₁ * w ∧
      Multiplicative.toAdd (u₁ c) = 0 ∧
      ∀ y ∈ Y, Multiplicative.toAdd (w y) ≤ D * Multiplicative.toAdd (u c) := by
  classical
  obtain ⟨ι, _, g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.exists_finite_generators_of_fg hM
  refine ⟨∑ i, ∑ y ∈ Y, Multiplicative.toAdd (g i y), fun u => ?_⟩
  obtain ⟨n, rfl⟩ := hg u
  let P : ι → Prop := fun i => Multiplicative.toAdd (g i c) = 0
  refine ⟨∏ i, g i ^ (if P i then n i else 0), ∏ i, g i ^ (if P i then 0 else n i), ?_, ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    split_ifs <;> simp
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_prod_pow_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : P i
    · rw [if_pos h, h, mul_zero]
    · rw [if_neg h, zero_mul]
  · intro y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_prod_pow_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidHomToNat.toAdd_prod_pow_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hD : Multiplicative.toAdd (g i y) ≤ ∑ i, ∑ y ∈ Y, Multiplicative.toAdd (g i y) :=
      le_trans (Finset.single_le_sum (f := fun y => Multiplicative.toAdd (g i y)) (fun _ _ => Nat.zero_le _) hy)
        (Finset.single_le_sum (f := fun i => ∑ y ∈ Y, Multiplicative.toAdd (g i y)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
    by_cases h : P i
    · rw [if_pos h, zero_mul]; exact Nat.zero_le _
    · rw [if_neg h]
      have h1 : 1 ≤ Multiplicative.toAdd (g i c) := Nat.one_le_iff_ne_zero.2 h
      calc n i * Multiplicative.toAdd (g i y) ≤ n i * (∑ i, ∑ y ∈ Y, Multiplicative.toAdd (g i y)) :=
            Nat.mul_le_mul_left _ hD
        _ ≤ n i * (∑ i, ∑ y ∈ Y, Multiplicative.toAdd (g i y)) * Multiplicative.toAdd (g i c) :=
            Nat.le_mul_of_pos_right _ h1
        _ = _ := by ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderRuleFaceQuotients.BoundedDecomposition

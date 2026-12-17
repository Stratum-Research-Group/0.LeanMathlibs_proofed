import Foliation.Curves.GlobalStep.GaloisStableProductIdeal

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra
open scoped Pointwise

universe u

section Div
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L]
variable (α : L → L) (s : L → K) (Sβ : Set K) (N : ℕ) (Co : Finset L) (S : Subalgebra k L) {r : ℕ} (x' : Fin r → L)

theorem eq_monomial_pow_mul_of_mem_image_pow (hβ : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c) {y : L}
    (hy : y ∈ algebraMap K L '' (Sβ ^ N)) : ∃ c ∈ S, y = (∏ i, x' i) ^ N * c := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hz
  have h : ∀ i : Fin N, ∃ c ∈ S, algebraMap K L (f i : K) = (∏ i, x' i) * c := fun i => hβ _ (f i).2
  choose c hcS hc using h
  refine ⟨∏ i, c i, S.prod_mem fun i _ => hcS i, ?_⟩
  rw [List.prod_ofFn, map_prod, Finset.prod_congr rfl fun i _ => hc i, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem monomial_pow_mul_div_mem (hx'S : ∀ m, x' m ∈ S) {u c : L} {e : Fin r → ℕ} (hu : u⁻¹ ∈ S) (he : ∀ m, e m < N) (hc : c ∈ S) :
    ((∏ i, x' i) ^ N * c) / (u * ∏ i, x' i ^ e i) ∈ S := by
  have h1 : (∏ i, x' i) ^ N / ∏ i, x' i ^ e i = ∏ i, x' i ^ (N - e i) := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => pow_div_pow_eq_pow_sub_of_lt (x' i) (he i)
  have h2 : ((∏ i, x' i) ^ N * c) / (u * ∏ i, x' i ^ e i) = u⁻¹ * ((∏ i, x' i) ^ N / ∏ i, x' i ^ e i) * c := by
    ring
  rw [h2, h1]
  exact S.mul_mem (S.mul_mem hu (S.prod_mem fun i _ => S.pow_mem (hx'S i) _)) hc

open Classical in

noncomputable def conjugateIdealGenerator (i : (L ≃ₐ[K] L) × Co) : L :=
  if i.1 (i.2 : L) ∈ S then algebraMap K L (s i.2) else i.1 (α i.2)

noncomputable def productIdealGenerator : L := ∏ i, conjugateIdealGenerator α s Co S i

def HasExponentBounds (i : (L ≃ₐ[K] L) × Co) : Prop :=
  (∃ (u : L) (e : Fin r → ℕ), u⁻¹ ∈ S ∧ algebraMap K L (s i.2) = u * ∏ m, x' m ^ e m ∧ ∀ m, e m < N) ∧
  (i.1 (i.2 : L) ∉ S → i.1 (i.2 : L) ≠ 0 ∧ (i.1 (i.2 : L))⁻¹ ∈ S ∧
    ∃ (u : L) (e : Fin r → ℕ), u⁻¹ ∈ S ∧ i.1 (α i.2) = u * ∏ m, x' m ^ e m ∧ ∀ m, e m < N)

variable {α s Sβ N Co S x'}

theorem algEquiv_apply_numerator_eq (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (i : (L ≃ₐ[K] L) × Co) : i.1 (α i.2) = i.1 (i.2 : L) * algebraMap K L (s i.2) := by
  have h0 : algebraMap K L (s i.2) ≠ 0 := (map_ne_zero _).2 (hs0 _ i.2.2)
  have : α i.2 = (i.2 : L) * algebraMap K L (s i.2) := ((eq_div_iff h0).1 (hc _ i.2.2)).symm
  rw [this, map_mul, AlgEquiv.commutes]

theorem conjugateIdealGenerator_ne_zero (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (hexp : ∀ i, HasExponentBounds α s N Co S x' i) (i : (L ≃ₐ[K] L) × Co) : conjugateIdealGenerator α s Co S i ≠ 0 := by
  have h0 : algebraMap K L (s i.2) ≠ 0 := (map_ne_zero _).2 (hs0 _ i.2.2)
  unfold conjugateIdealGenerator
  split_ifs with h
  · exact h0
  · rw [algEquiv_apply_numerator_eq hs0 hc i]; exact mul_ne_zero ((hexp i).2 h).1 h0

theorem conjugateIdealGenerator_mem_conjugateIdealGenerators (i : (L ≃ₐ[K] L) × Co) : conjugateIdealGenerator α s Co S i ∈ conjugateIdealGenerators α s Sβ N Co i := by
  unfold conjugateIdealGenerator
  split_ifs
  · exact Or.inl (Or.inr rfl)
  · exact Or.inl (Or.inl rfl)

theorem self_div_self_mem_subalgebra (y : L) : y / y ∈ S := by
  by_cases hy : y = 0
  · rw [hy, zero_div]; exact S.zero_mem
  · rw [div_self hy]; exact S.one_mem

theorem div_conjugateIdealGenerator_mem (hx'S : ∀ m, x' m ∈ S) (hβ : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c)
    (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (hexp : ∀ i, HasExponentBounds α s N Co S x' i) (i : (L ≃ₐ[K] L) × Co) {y : L} (hy : y ∈ conjugateIdealGenerators α s Sβ N Co i) :
    y / conjugateIdealGenerator α s Co S i ∈ S := by
  have h0 : algebraMap K L (s i.2) ≠ 0 := (map_ne_zero _).2 (hs0 _ i.2.2)
  unfold conjugateIdealGenerator
  split_ifs with h
  · rcases hy with (rfl | rfl) | hy
    · rw [algEquiv_apply_numerator_eq hs0 hc i, mul_div_cancel_right₀ _ h0]; exact h
    · exact self_div_self_mem_subalgebra _
    · obtain ⟨c, hcS, rfl⟩ := eq_monomial_pow_mul_of_mem_image_pow Sβ N S x' hβ hy
      obtain ⟨u, e, hu, hue, he⟩ := (hexp i).1
      rw [hue]; exact monomial_pow_mul_div_mem N S x' hx'S hu he hcS
  · obtain ⟨hne, hinv, u, e, hu, hue, he⟩ := (hexp i).2 h
    rcases hy with (rfl | rfl) | hy
    · exact self_div_self_mem_subalgebra _
    · rw [algEquiv_apply_numerator_eq hs0 hc i, div_mul_cancel_right₀ h0]; exact hinv
    · obtain ⟨c, hcS, rfl⟩ := eq_monomial_pow_mul_of_mem_image_pow Sβ N S x' hβ hy
      rw [hue]; exact monomial_pow_mul_div_mem N S x' hx'S hu he hcS

theorem productIdealGenerator_mem_productIdealGenerators : productIdealGenerator α s Co S ∈ productIdealGenerators α s Sβ N Co := prod_mem_productIdealGenerators α s Sβ N Co _ conjugateIdealGenerator_mem_conjugateIdealGenerators

theorem productIdealGenerator_ne_zero (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (hexp : ∀ i, HasExponentBounds α s N Co S x' i) : productIdealGenerator α s Co S ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => conjugateIdealGenerator_ne_zero hs0 hc hexp i

theorem div_productIdealGenerator_mem (hx'S : ∀ m, x' m ∈ S) (hβ : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c)
    (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (hexp : ∀ i, HasExponentBounds α s N Co S x' i) {x : L} (hx : x ∈ productIdealGenerators α s Sβ N Co) : x / productIdealGenerator α s Co S ∈ S := by
  obtain ⟨g, hg, rfl⟩ := (mem_productIdealGenerators_iff α s Sβ N Co x).1 hx
  unfold productIdealGenerator
  rw [← Finset.prod_div_distrib]
  exact S.prod_mem fun i _ => div_conjugateIdealGenerator_mem hx'S hβ hs0 hc hexp i (hg i)

theorem exists_mem_productIdealGenerators_div_eq_coordinate (hs0 : ∀ c ∈ Co, s c ≠ 0) (hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c))
    (hexp : ∀ i, HasExponentBounds α s N Co S x' i) (hCoS : ∀ c ∈ Co, c ∈ S) (c : L) (hcC : c ∈ Co) :
    ∃ j' ∈ productIdealGenerators α s Sβ N Co, j' / productIdealGenerator α s Co S = c := by
  classical
  let i0 : (L ≃ₐ[K] L) × Co := (1, ⟨c, hcC⟩)
  let g' := Function.update (conjugateIdealGenerator α s Co S) i0 (α c)
  refine ⟨∏ i, g' i, prod_mem_productIdealGenerators α s Sβ N Co _ fun i => ?_, ?_⟩
  · by_cases hi : i = i0
    · subst hi; simp only [g', Function.update_self]; exact Or.inl (Or.inl rfl)
    · simp only [g', Function.update_of_ne hi]; exact conjugateIdealGenerator_mem_conjugateIdealGenerators i
  · have hi0 : i0.1 (i0.2 : L) ∈ S := by
      show (1 : L ≃ₐ[K] L) c ∈ S
      rw [AlgEquiv.one_apply]; exact hCoS c hcC
    have hg0 : conjugateIdealGenerator α s Co S i0 = algebraMap K L (s c) := by
      unfold conjugateIdealGenerator; rw [if_pos hi0]
    unfold productIdealGenerator
    rw [Finset.prod_update_of_mem (Finset.mem_univ i0), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      hg0, Finset.sdiff_singleton_eq_erase]
    have hr : ∏ x ∈ Finset.univ.erase i0, conjugateIdealGenerator α s Co S x ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => conjugateIdealGenerator_ne_zero hs0 hc hexp i
    rw [mul_div_mul_right _ _ hr, ← hc c hcC]

end Div

end Foliation.Curves.GlobalStep

import Foliation.Curves.GlobalStep.ProductIdealPrincipalAtPoint

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L]

theorem exists_hasExponentBounds (α : L → L) (s : L → K) (Co : Finset L) (S : Subalgebra k L) {r : ℕ} (x' : Fin r → L)
    (h3 : ∀ c ∈ Co, ∃ (u : L) (e : Fin r → ℕ), u⁻¹ ∈ S ∧ algebraMap K L (s c) = u * ∏ i, x' i ^ e i)
    (h4 : ∀ σ : L ≃ₐ[K] L, ∀ c ∈ Co, σ c ∈ S ∨ (σ c ≠ 0 ∧ (σ c)⁻¹ ∈ S ∧
      ∃ (u : L) (e : Fin r → ℕ), u⁻¹ ∈ S ∧ σ (α c) = u * ∏ i, x' i ^ e i)) :
    ∃ N : ℕ, ∀ i, HasExponentBounds α s N Co S x' i := by
  classical
  have H3 : ∀ i : (L ≃ₐ[K] L) × Co, ∃ (u : L) (e : Fin r → ℕ), u⁻¹ ∈ S ∧
      algebraMap K L (s i.2) = u * ∏ m, x' m ^ e m := fun i => h3 _ i.2.2
  have H4 : ∀ i : (L ≃ₐ[K] L) × Co, ∃ e : Fin r → ℕ, i.1 (i.2 : L) ∉ S → i.1 (i.2 : L) ≠ 0 ∧
      (i.1 (i.2 : L))⁻¹ ∈ S ∧ ∃ u : L, u⁻¹ ∈ S ∧ i.1 (α i.2) = u * ∏ m, x' m ^ e m := by
    intro i
    rcases h4 i.1 _ i.2.2 with h | ⟨h0, hinv, u, e, hu, he⟩
    · exact ⟨0, fun h' => (h' h).elim⟩
    · exact ⟨e, fun _ => ⟨h0, hinv, u, hu, he⟩⟩
  choose u3 e3 h3' using H3
  choose e4 h4' using H4
  let N := ∑ i, ∑ m, (e3 i m + e4 i m) + 1
  have hb : ∀ i m, e3 i m + e4 i m < N := by
    intro i m
    have h1 : e3 i m + e4 i m ≤ ∑ m', (e3 i m' + e4 i m') :=
      Finset.single_le_sum (f := fun m' => e3 i m' + e4 i m') (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    have h2 : ∑ m', (e3 i m' + e4 i m') ≤ ∑ i', ∑ m', (e3 i' m' + e4 i' m') :=
      Finset.single_le_sum (f := fun i' => ∑ m', (e3 i' m' + e4 i' m')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  refine ⟨N, fun i => ⟨⟨u3 i, e3 i, (h3' i).1, (h3' i).2, fun m => by have := hb i m; omega⟩, fun hn => ?_⟩⟩
  obtain ⟨h0, hinv, u, hu, he⟩ := h4' i hn
  exact ⟨h0, hinv, u, e4 i, hu, he, fun m => by have := hb i m; omega⟩

end

end Foliation.Curves.GlobalStep

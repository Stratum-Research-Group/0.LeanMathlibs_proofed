import Mathlib

namespace LargeCharacteristic

structure IsSaturatedField (k : Type*) [Field k] : Prop where
  isSepClosed : IsSepClosed k
  exists_common_zero : ∀ S : Set (MvPolynomial ℕ k), S.Countable →
    (∀ F : Finset (MvPolynomial ℕ k), ↑F ⊆ S → ∃ x : ℕ → k, ∀ f ∈ F, MvPolynomial.eval x f = 0) →
    ∃ x : ℕ → k, ∀ f ∈ S, MvPolynomial.eval x f = 0

variable {k : Type*} [Field k]

theorem IsSaturatedField.exists_common_zero_of_family (hk : IsSaturatedField k) (f : ℕ → MvPolynomial ℕ k)
    (h : ∀ n : ℕ, ∃ x : ℕ → k, ∀ m ≤ n, MvPolynomial.eval x (f m) = 0) :
    ∃ x : ℕ → k, ∀ m, MvPolynomial.eval x (f m) = 0 := by
  classical
  obtain ⟨x, hx⟩ := hk.exists_common_zero (Set.range f) (Set.countable_range f) (by
    intro F hF
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ g ∈ F, ∃ m ≤ n, f m = g := by
      choose! e he using fun g (hg : g ∈ F) => hF hg
      refine ⟨F.sup e, fun g hg => ⟨e g, Finset.le_sup hg, he g hg⟩⟩
    obtain ⟨x, hx⟩ := h n
    refine ⟨x, fun g hg => ?_⟩
    obtain ⟨m, hm, rfl⟩ := hn g hg
    exact hx m hm)
  exact ⟨x, fun m => hx _ ⟨m, rfl⟩⟩

theorem IsSaturatedField.exists_root (hk : IsSaturatedField k) {f : Polynomial k} (hf : f.Separable)
    (hd : f.degree ≠ 0) : ∃ x, f.IsRoot x := by
  have := hk.isSepClosed
  exact IsSepClosed.exists_root f hd hf

end LargeCharacteristic

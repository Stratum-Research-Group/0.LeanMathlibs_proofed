import Mathlib
namespace Desingularization.WeakFactorization.ToricPointConstruction

variable {n : ℕ}

theorem isPWO_nat_vectors (A : Set (Fin n → ℕ)) : A.IsPWO := by
  exact Set.isPWO_of_wellQuasiOrderedLE A

theorem dickson_lemma (A : Set (Fin n → ℕ)) : ∃ T : Finset (Fin n → ℕ), ↑T ⊆ A ∧ ∀ a ∈ A, ∃ t ∈ T, t ≤ a := by
  classical
  have hA : A.IsPWO := isPWO_nat_vectors A
  let M : Set (Fin n → ℕ) := {a | a ∈ A ∧ ∀ b ∈ A, b ≤ a → a ≤ b}
  have hMA : M ⊆ A := fun a ha => ha.1
  have hMfin : M.Finite := by
    refine IsAntichain.finite_of_partiallyWellOrderedOn ?_ (hA.mono hMA)
    intro a ha b hb hab hle
    exact hab (le_antisymm hle (hb.2 a ha.1 hle))
  refine ⟨hMfin.toFinset, ?_, ?_⟩
  · intro a ha
    exact hMA (hMfin.mem_toFinset.mp ha)
  · intro a ha
    obtain ⟨m, ⟨hmA, hma⟩, hmin⟩ :=
      (wellFounded_lt (α := Fin n → ℕ)).has_min {b | b ∈ A ∧ b ≤ a} ⟨a, ha, le_rfl⟩
    refine ⟨m, hMfin.mem_toFinset.mpr ⟨hmA, ?_⟩, hma⟩
    intro b hb hbm
    by_contra hc
    exact hmin b ⟨hb, hbm.trans hma⟩ (lt_of_le_of_ne hbm (fun h => hc (h ▸ le_rfl)))

def nonnegOn (J : Fin n → Prop) : Set (Fin n → ℤ) := {m | ∀ j, J j → 0 ≤ m j}

noncomputable def natCoordsOn (J : Fin n → Prop) (m : Fin n → ℤ) : Fin n → ℕ :=
  fun j => by classical exact if J j then (m j).toNat else 0

theorem sub_mem_nonnegOn {J : Fin n → Prop} {m t : Fin n → ℤ} (hm : m ∈ nonnegOn J) (ht : t ∈ nonnegOn J)
    (hle : natCoordsOn J t ≤ natCoordsOn J m) : m - t ∈ nonnegOn J := by
  intro j hj
  have h := hle j
  simp only [natCoordsOn, if_pos hj] at h
  have h1 := hm j hj
  have h2 := ht j hj
  simp only [Pi.sub_apply]
  omega

theorem exists_finite_basis_of_weight_slice (J : Fin n → Prop) (wt : (Fin n → ℤ) →+ ℤ) (l : ℤ) :
    ∃ T : Finset (Fin n → ℤ), (∀ t ∈ T, t ∈ nonnegOn J ∧ wt t = l) ∧
      ∀ m ∈ nonnegOn J, wt m = l → ∃ t ∈ T, m - t ∈ nonnegOn J := by
  classical
  let S : Set (Fin n → ℤ) := {m | m ∈ nonnegOn J ∧ wt m = l}
  obtain ⟨T', hT'S, hT'⟩ := dickson_lemma (natCoordsOn J '' S)
  let g : (Fin n → ℕ) → (Fin n → ℤ) := Function.invFunOn (natCoordsOn J) S
  have hg : ∀ x ∈ natCoordsOn J '' S, g x ∈ S ∧ natCoordsOn J (g x) = x :=
    fun x hx => Function.invFunOn_pos hx
  refine ⟨T'.image g, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact (hg x (hT'S hx)).1
  · intro m hm hwm
    obtain ⟨x, hx, hxle⟩ := hT' (natCoordsOn J m) ⟨m, ⟨hm, hwm⟩, rfl⟩
    obtain ⟨hgS, hgx⟩ := hg x (hT'S hx)
    refine ⟨g x, Finset.mem_image_of_mem g hx, ?_⟩
    exact sub_mem_nonnegOn hm hgS.1 (by rw [hgx]; exact hxle)

end Desingularization.WeakFactorization.ToricPointConstruction

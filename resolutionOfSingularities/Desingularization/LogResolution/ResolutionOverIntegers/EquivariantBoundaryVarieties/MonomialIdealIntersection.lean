import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A)
variable (hQ : IsQuasiRegular x ⊥ Finset.univ)
  (hK : ∀ (I : Ideal A) (g : A), (∀ n, g ∈ I ⊔ monomialDegreeIdeal x Finset.univ n) → g ∈ I)
include hQ hK

theorem mem_monomialIdeal_inter {E F : Set (ι → ℕ)} (hE : IsUpperSet E) (hF : IsUpperSet F) {g : A} (hgE : g ∈ monomialIdeal x E)
    (hgF : g ∈ monomialIdeal x F) : g ∈ monomialIdeal x (E ∩ F) := by
  classical
  refine hK _ g fun n => ?_
  induction n with
  | zero => rw [monomialDegreeIdeal_zero]; exact Submodule.mem_sup_right Submodule.mem_top
  | succ n ih =>
    obtain ⟨u, hu, h, hh, rfl⟩ := Submodule.mem_sup.mp ih
    have huE : u ∈ monomialIdeal x E := monomialIdeal_mono x Set.inter_subset_left hu
    have huF : u ∈ monomialIdeal x F := monomialIdeal_mono x Set.inter_subset_right hu
    have hhE : h ∈ monomialIdeal x E := by
      have : h = (u + h) - u := by ring
      rw [this]; exact sub_mem hgE huE
    have hhF : h ∈ monomialIdeal x F := by
      have : h = (u + h) - u := by ring
      rw [this]; exact sub_mem hgF huF
    obtain ⟨T, hT, c, v, hv, rfl⟩ := exists_sum_monomial_add_of_mem_monomialIdeal x (mem_monomialIdeal_inter_of_mem_monomialDegreeIdeal x hQ hE n hhE hh)
    have hsF : ∑ a ∈ T, monomial x a * c a ∈ monomialIdeal x F ⊔ monomialDegreeIdeal x Finset.univ (n + 1) := by
      have : ∑ a ∈ T, monomial x a * c a = (∑ a ∈ T, monomial x a * c a + v) - v := by ring
      rw [this]
      exact sub_mem (Submodule.mem_sup_left hhF) (Submodule.mem_sup_right (monomialIdeal_le_monomialDegreeIdeal x E _ hv))
    have hc := coeff_mem_monomialDegreeIdeal_one_of_notMem_of_sum_mem x hQ hF (fun a ha => (hT a ha).2) hsF
    rw [← Finset.sum_filter_add_sum_filter_not T (fun a => a ∈ F)]
    have h1 : ∑ a ∈ T.filter (fun a => a ∈ F), monomial x a * c a ∈ monomialIdeal x (E ∩ F) :=
      Submodule.sum_mem _ fun a ha => Ideal.mul_mem_right _ _
        (monomial_mem_monomialIdeal x ⟨(hT a (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩)
    have h2 : ∑ a ∈ T.filter (fun a => a ∉ F), monomial x a * c a ∈ monomialDegreeIdeal x Finset.univ (n + 1) := by
      refine Submodule.sum_mem _ fun a ha => ?_
      have := monomial_mul_mem_monomialDegreeIdeal x (supportedIn_univ a) (hc a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
      rwa [(hT a (Finset.mem_filter.mp ha).1).2, add_comm] at this
    exact add_mem (Submodule.mem_sup_left hu) (add_mem (add_mem (Submodule.mem_sup_left h1)
      (Submodule.mem_sup_right h2)) (Submodule.mem_sup_right (monomialIdeal_le_monomialDegreeIdeal x E _ hv)))

theorem mem_monomialIdeal_preimage_add_of_monomial_mul_mem {E : Set (ι → ℕ)} (hE : IsUpperSet E) (b : ι → ℕ) {g : A} (hg : monomial x b * g ∈ monomialIdeal x E) :
    g ∈ monomialIdeal x {a | a + b ∈ E} := by
  classical
  refine hK _ g fun n => ?_
  induction n with
  | zero => rw [monomialDegreeIdeal_zero]; exact Submodule.mem_sup_right Submodule.mem_top
  | succ n ih =>
    obtain ⟨u, hu, h, hh, rfl⟩ := Submodule.mem_sup.mp ih
    obtain ⟨j, hj, T, hT, c, d, hd, rfl⟩ :=
      exists_sum_monomial_add_of_mem_sup_monomialDegreeIdeal x (J := ⊥) (V := Finset.univ) (n := n) (by rw [bot_sup_eq]; exact hh)
    rw [Submodule.mem_bot] at hj; subst hj
    have hinj : Set.InjOn (fun a : ι → ℕ => a + b) ↑T := fun a _ a' _ h => add_right_cancel h
    have hsum : ∑ a ∈ T.image (fun a => a + b), monomial x a * c (a - b) =
        monomial x b * ∑ a ∈ T, monomial x a * c a := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [add_tsub_cancel_right, monomial_add]; ring
    have hs : ∑ a ∈ T.image (fun a => a + b), monomial x a * c (a - b) ∈
        monomialIdeal x E ⊔ monomialDegreeIdeal x Finset.univ (n + totalDegree b + 1) := by
      rw [hsum]
      have : monomial x b * ∑ a ∈ T, monomial x a * c a =
          monomial x b * (u + (0 + ∑ a ∈ T, monomial x a * c a + d)) - monomial x b * u - monomial x b * d := by ring
      rw [this]
      refine sub_mem (sub_mem (Submodule.mem_sup_left hg) (Submodule.mem_sup_left (monomial_mul_mem_monomialIdeal_of_mem_preimage_add x b hu)))
        (Submodule.mem_sup_right ?_)
      have := monomial_mul_mem_monomialDegreeIdeal x (supportedIn_univ b) hd
      rwa [show n + 1 + totalDegree b = n + totalDegree b + 1 by omega] at this
    have hc := coeff_mem_monomialDegreeIdeal_one_of_notMem_of_sum_mem x hQ hE (n := n + totalDegree b) (T := T.image (fun a => a + b)) (c := fun a => c (a - b))
      (fun a ha => by
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        rw [totalDegree_add, (hT a' ha').2]) hs
    rw [← Finset.sum_filter_add_sum_filter_not T (fun a => a + b ∈ E)]
    have h1 : ∑ a ∈ T.filter (fun a => a + b ∈ E), monomial x a * c a ∈ monomialIdeal x {a | a + b ∈ E} :=
      Submodule.sum_mem _ fun a ha => Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal x (Finset.mem_filter.mp ha).2)
    have h2 : ∑ a ∈ T.filter (fun a => a + b ∉ E), monomial x a * c a ∈ monomialDegreeIdeal x Finset.univ (n + 1) := by
      refine Submodule.sum_mem _ fun a ha => ?_
      have hca := hc (a + b) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1)
        (Finset.mem_filter.mp ha).2
      simp only [add_tsub_cancel_right] at hca
      have := monomial_mul_mem_monomialDegreeIdeal x (supportedIn_univ a) hca
      rwa [(hT a (Finset.mem_filter.mp ha).1).2, add_comm] at this
    exact add_mem (Submodule.mem_sup_left hu) (add_mem (add_mem (by simp)
      (add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))) (Submodule.mem_sup_right hd))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

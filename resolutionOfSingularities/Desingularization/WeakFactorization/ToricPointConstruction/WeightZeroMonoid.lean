import Desingularization.WeakFactorization.ToricPointConstruction.NonnegativeCoordinates
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction

variable {n : ℕ}

def weightZeroMonoid (J : Fin n → Prop) (wt : (Fin n → ℤ) →+ ℤ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {m | m ∈ nonnegOn J ∧ wt m = 0}
  zero_mem' := ⟨fun _ _ => le_rfl, map_zero wt⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun j hj => add_nonneg (ha j hj) (hb j hj), by rw [map_add, ha', hb', add_zero]⟩

def weightZeroLattice (J : Fin n → Prop) (wt : (Fin n → ℤ) →+ ℤ) : AddSubgroup (Fin n → ℤ) where
  carrier := {m | (∀ j, J j → m j = 0) ∧ wt m = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero wt⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun j hj => by simp [ha j hj, hb j hj], by rw [map_add, ha', hb', add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨fun j hj => by simp [ha j hj], by rw [map_neg, ha', neg_zero]⟩

theorem weightZeroLattice_fg (J : Fin n → Prop) (wt : (Fin n → ℤ) →+ ℤ) :
    ∃ s : Finset (Fin n → ℤ), AddSubgroup.closure (s : Set (Fin n → ℤ)) = weightZeroLattice J wt := by
  have h : (AddSubgroup.toIntSubmodule (weightZeroLattice J wt)).FG := IsNoetherian.noetherian _
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply_fun Submodule.toAddSubgroup at hS
  simpa only [Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.toIntSubmodule_toAddSubgroup] using hS

theorem natCoordsOn_sub {J : Fin n → Prop} {m t : Fin n → ℤ} (hm : m ∈ nonnegOn J) (ht : t ∈ nonnegOn J)
    (hle : natCoordsOn J t ≤ natCoordsOn J m) : natCoordsOn J (m - t) = natCoordsOn J m - natCoordsOn J t := by
  classical
  funext j
  have hj := hle j
  simp only [natCoordsOn, Pi.sub_apply] at hj ⊢
  split_ifs at hj ⊢ with h
  · have h1 := hm j h
    have h2 := ht j h
    omega
  · rfl

private theorem mem_weightZeroMonoid_iff' {J : Fin n → Prop} {wt : (Fin n → ℤ) →+ ℤ} {m : Fin n → ℤ} :
    m ∈ weightZeroMonoid J wt ↔ m ∈ nonnegOn J ∧ wt m = 0 := Iff.rfl

private theorem mem_weightZeroLattice_iff' {J : Fin n → Prop} {wt : (Fin n → ℤ) →+ ℤ} {m : Fin n → ℤ} :
    m ∈ weightZeroLattice J wt ↔ (∀ j, J j → m j = 0) ∧ wt m = 0 := Iff.rfl

theorem weightZeroMonoid_fg (J : Fin n → Prop) (wt : (Fin n → ℤ) →+ ℤ) : (weightZeroMonoid J wt).FG := by
  classical
  obtain ⟨S, hS⟩ := weightZeroLattice_fg J wt
  obtain ⟨T, hTA, hT⟩ := dickson_lemma
    (natCoordsOn J '' {m | m ∈ weightZeroMonoid J wt ∧ natCoordsOn J m ≠ 0})
  have hpre : ∀ t ∈ T, ∃ m, (m ∈ weightZeroMonoid J wt ∧ natCoordsOn J m ≠ 0) ∧ natCoordsOn J m = t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := hTA ht
    exact ⟨x, hx, rfl⟩
  choose! g hgM hg using hpre
  have hLsub : ∀ x ∈ weightZeroLattice J wt, x ∈ weightZeroMonoid J wt := by
    intro x hx
    rw [mem_weightZeroLattice_iff'] at hx
    exact mem_weightZeroMonoid_iff'.mpr ⟨fun j hj => (hx.1 j hj).ge, hx.2⟩
  let U := T.image g ∪ S ∪ S.image Neg.neg
  refine (AddSubmonoid.fg_iff _).2 ⟨(U : Set (Fin n → ℤ)), le_antisymm ?_ ?_, U.finite_toSet⟩ <;>
    dsimp only [U]
  · rw [AddSubmonoid.closure_le]
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image] at hx
    rcases hx with (⟨t, ht, rfl⟩ | hx) | ⟨s, hs, rfl⟩
    · exact (hgM t ht).1
    · exact hLsub x (hS ▸ AddSubgroup.subset_closure hx)
    · exact hLsub _ ((weightZeroLattice J wt).neg_mem (hS ▸ AddSubgroup.subset_closure hs))
  · intro m hm
    obtain ⟨k, hk⟩ : ∃ k, ∑ j, natCoordsOn J m j = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing m with
    | _ k ih =>
      rw [mem_weightZeroMonoid_iff'] at hm
      by_cases h0 : natCoordsOn J m = 0
      · have hL : m ∈ weightZeroLattice J wt := by
          refine mem_weightZeroLattice_iff'.mpr ⟨fun j hj => ?_, hm.2⟩
          have h1 := congrFun h0 j
          simp only [natCoordsOn, if_pos hj, Pi.zero_apply] at h1
          have h2 := hm.1 j hj
          omega
        rw [← hS] at hL
        have hc : m ∈ (AddSubgroup.closure (S : Set (Fin n → ℤ))).toAddSubmonoid := hL
        rw [AddSubgroup.closure_toAddSubmonoid] at hc
        refine AddSubmonoid.closure_mono ?_ hc
        rintro x (hx | hx)
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩))
      · obtain ⟨t, htT, htle⟩ := hT _ ⟨m, ⟨mem_weightZeroMonoid_iff'.mpr hm, h0⟩, rfl⟩
        have hgm := hgM t htT
        have hgt := hg t htT
        have hgm1 := mem_weightZeroMonoid_iff'.mp hgm.1
        have hle : natCoordsOn J (g t) ≤ natCoordsOn J m := by
          rw [hgt]
          exact htle
        have hsub : m - g t ∈ weightZeroMonoid J wt :=
          mem_weightZeroMonoid_iff'.mpr ⟨sub_mem_nonnegOn hm.1 hgm1.1 hle,
            by rw [map_sub, hm.2, hgm1.2, sub_zero]⟩
        have hcoord : natCoordsOn J (m - g t) = natCoordsOn J m - t := by
          rw [natCoordsOn_sub hm.1 hgm1.1 hle, hgt]
        have ht0 : t ≠ 0 := hgt ▸ hgm.2
        obtain ⟨j0, hj0⟩ := Function.ne_iff.mp ht0
        have hlt : ∑ j, natCoordsOn J (m - g t) j < k := by
          rw [hcoord, ← hk]
          apply Finset.sum_lt_sum
          · intro j _
            exact Nat.sub_le _ _
          · refine ⟨j0, Finset.mem_univ _, ?_⟩
            have h3 : t j0 ≤ natCoordsOn J m j0 := htle j0
            have h5 : t j0 ≠ 0 := hj0
            show natCoordsOn J m j0 - t j0 < natCoordsOn J m j0
            omega
        have h1 := ih _ hlt hsub rfl
        have h2 : g t ∈ AddSubmonoid.closure
            ((T.image g ∪ S ∪ S.image Neg.neg : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) :=
          AddSubmonoid.subset_closure (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem g htT))))
        have h4 := add_mem h1 h2
        rwa [sub_add_cancel] at h4

end Desingularization.WeakFactorization.ToricPointConstruction

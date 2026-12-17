import Desingularization.SemistableReduction.SeriesFamilies.TorificationGeneratingMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c M : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ)

def freeLattice : AddSubgroup (ExponentLattice r c) where
  carrier := {x | ∀ i ∈ zeroExponentDirections g, x.2.1 i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    show a.2.1 i + b.2.1 i = 0
    rw [ha i hi, hb i hi, add_zero]
  neg_mem' := by
    intro a ha i hi
    show -a.2.1 i = 0
    rw [ha i hi, neg_zero]

theorem torificationGeneratingMonoidFree_le_freeLattice : ∀ x ∈ torificationGeneratingMonoidFree Q wt g, x ∈ freeLattice g := by
  intro x hx
  have hle : torificationGeneratingMonoidFree Q wt g ≤ (freeLattice g).toAddSubmonoid := by
    rw [torificationGeneratingMonoidFree, AddSubmonoid.closure_le]
    rintro y (hy | ⟨l, m, hm, hml, rfl⟩)
    · exact fun i hi => (mem_coneVanishingOn.1 hy).2.2 i (Finset.mem_coe.2 hi)
    · intro i hi
      show m.2.1 i - (g l).2.1 i = 0
      rw [(mem_coneVanishingOn.1 hm).2.2 i (Finset.mem_coe.2 hi), generator_coord_eq_zero g l i hi, sub_zero]
  exact hle hx

theorem coneVanishingOn_le_torificationGeneratingMonoidFree {x : ExponentLattice r c} (hx : x ∈ coneVanishingOn Q c (zeroExponentDirections g)) : x ∈ torificationGeneratingMonoidFree Q wt g :=
  AddSubmonoid.subset_closure (Or.inl hx)

theorem exists_eq_sub_of_mem_freeLattice (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    ∀ x ∈ freeLattice g, ∃ a ∈ torificationGeneratingMonoidFree Q wt g, ∃ b ∈ torificationGeneratingMonoidFree Q wt g, x = a - b := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    exists_sub_eq_of_coord_eq_zero hgen (zeroExponentDirections g : Set (Fin c)) x (fun i hi => hx i (Finset.mem_coe.1 hi))
  exact ⟨a, coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g ha, b, coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g hb, rfl⟩

theorem torificationGeneratingMonoidFree_fg (hM : 0 < M) (hfg : Q.FG) (hq : q * wt (nu r c) = M) : (torificationGeneratingMonoidFree Q wt g).FG := by
  obtain ⟨G, -, hG, hS⟩ :=
    exists_finite_fiber_representatives (coneVanishingOn Q c (zeroExponentDirections g)) (coneVanishingOn_fg hfg _) wt (nu r c) (nu_mem_coneVanishingOn Q _) (neg_nu_mem_coneVanishingOn Q _) q M hq hM
  choose S hSf hSP hSm using fun l : Fin M => hS ((l : ℕ) : ℤ)
  obtain ⟨s0, hs0, -⟩ := (coneVanishingOn_fg (c := c) hfg (zeroExponentDirections g : Set (Fin c))).exists_minimal_closure_eq
  rw [AddSubmonoid.fg_iff]
  have hcl : (coneVanishingOn Q c (zeroExponentDirections g) : Set (ExponentLattice r c)) ⊆
      AddSubmonoid.closure ((s0 : Set (ExponentLattice r c)) ∪ ⋃ l, (fun s => s - g l) '' S l) := by
    intro x hx
    rw [← hs0] at hx
    exact AddSubmonoid.closure_mono Set.subset_union_left hx
  refine ⟨(s0 : Set (ExponentLattice r c)) ∪ ⋃ l, (fun s => s - g l) '' S l, le_antisymm ?_ ?_, ?_⟩
  · rw [AddSubmonoid.closure_le]
    rintro x (hx | hx)
    · exact AddSubmonoid.subset_closure (Or.inl (hs0 ▸ AddSubmonoid.subset_closure hx))
    · obtain ⟨l, s, hs, rfl⟩ := Set.mem_iUnion.1 hx
      exact AddSubmonoid.subset_closure (Or.inr ⟨l, s, (hSP l s hs).1, (hSP l s hs).2, rfl⟩)
  · rw [torificationGeneratingMonoidFree, AddSubmonoid.closure_le]
    rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
    · exact hcl hx
    · obtain ⟨s, hs, hms⟩ := hSm l m hm hml
      have hGle : AddSubmonoid.closure G ≤ coneVanishingOn Q c (zeroExponentDirections g) :=
        AddSubmonoid.closure_le.2 fun x hx => (hG x hx).1
      have e : m - g l = (m - s) + (s - g l) := by abel
      rw [e]
      exact add_mem (hcl (hGle hms))
        (AddSubmonoid.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨l, s, hs, rfl⟩)))
  · exact s0.finite_toSet.union (Set.finite_iUnion fun l => (hSf l).image _)

theorem exists_nsmul_sub_mem_torificationGeneratingMonoidFree {a₀ : Fin r → ℤ} (hunit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q)
    (hgQ : ∀ l, g l ∈ augmentedMonoid Q c) {m₁ : ExponentLattice r c} (hm₁ : m₁ ∈ augmentedMonoid Q c) (hm₁2 : m₁.2.1 = 0)
    (hw₁ : wt m₁ = 1) :
    ∀ b ∈ torificationGeneratingMonoidFree Q wt g, ∃ N : ℕ, N • ((a₀, 0, 0) : ExponentLattice r c) - b ∈ torificationGeneratingMonoidFree Q wt g := by
  set A : ExponentLattice r c := (a₀, 0, 0) with hA
  let U : AddSubmonoid (ExponentLattice r c) :=
    { carrier := {b | ∃ N : ℕ, N • A - b ∈ torificationGeneratingMonoidFree Q wt g}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨N + N', ?_⟩
        have e : (N + N') • A - (x + y) = (N • A - x) + (N' • A - y) := by rw [add_smul]; abel
        rw [e]
        exact add_mem hN hN' }
  have u1 : ∀ a ∈ Q, ((a, 0, 0) : ExponentLattice r c) ∈ U := by
    intro a ha
    obtain ⟨N, hN⟩ := hunit a ha
    refine ⟨N, coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (mem_coneVanishingOn.2 ⟨?_, fun j => ?_, fun j _ => ?_⟩)⟩
    · simpa [hA] using hN
    · simp [hA]
    · simp [hA]
  have u2 : ∀ k : ℤ, k • nu r c ∈ U := by
    intro k
    refine ⟨0, coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g ?_⟩
    rw [zero_smul, zero_sub, ← neg_smul]
    exact zsmul_nu_mem_coneVanishingOn Q _ _
  have u3 : ∀ j, j ∉ zeroExponentDirections g → regularBasisVector r j ∈ U := by
    intro j hj
    rw [mem_zeroExponentDirections] at hj
    push Not at hj
    obtain ⟨l, hl⟩ := hj
    have hl1 : 1 ≤ (g l).2.1 j := by have := (hgQ l).2 j; omega
    obtain ⟨N, hN⟩ := hunit ((l : ℕ) • m₁.1) (Q.nsmul_mem hm₁.1 _)
    refine ⟨N, ?_⟩
    have e1 : N • A - regularBasisVector r j =
        (N • A - (l : ℕ) • m₁) + ((l : ℕ) • m₁ - g l) + (g l - regularBasisVector r j) := by abel
    rw [e1]
    refine add_mem (add_mem (coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i _ => ?_⟩)) ?_)
      (coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i hi => ?_⟩))
    · simpa [hA] using hN
    · simp [hA, hm₁2]
    · simp [hA, hm₁2]
    · refine AddSubmonoid.subset_closure (Or.inr ⟨l, (l : ℕ) • m₁, ?_, ?_, rfl⟩)
      · exact AddSubmonoid.nsmul_mem _ (mem_coneVanishingOn.2 ⟨hm₁.1, hm₁.2, fun i _ => by rw [hm₁2]; rfl⟩) _
      · rw [map_nsmul, hw₁]; simp
    · simpa [regularBasisVector] using (hgQ l).1
    · simp only [regularBasisVector, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using (hgQ l).2 i
    · have hgi := generator_coord_eq_zero g l i (Finset.mem_coe.1 hi)
      have hij : i ≠ j := by rintro rfl; exact hl hgi
      simp [regularBasisVector, hij, hgi]
  have u4 : ∀ x ∈ coneVanishingOn Q c (zeroExponentDirections g), x ∈ U := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_coneVanishingOn.1 hx
    rw [eq_add_sum_nsmul_regularBasisVector x h2]
    refine add_mem (add_mem (u1 _ h1) (AddSubmonoid.sum_mem _ fun j _ => ?_)) (u2 _)
    by_cases hj : j ∈ zeroExponentDirections g
    · rw [h3 j (Finset.mem_coe.2 hj)]
      simp only [Int.toNat_zero, zero_smul]
      exact zero_mem _
    · exact AddSubmonoid.nsmul_mem _ (u3 j hj) _
  have u5 : torificationGeneratingMonoidFree Q wt g ≤ U := by
    rw [torificationGeneratingMonoidFree, AddSubmonoid.closure_le]
    rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
    · exact u4 x hx
    · obtain ⟨N, hN⟩ := u4 m hm
      refine ⟨N, ?_⟩
      have e : N • A - (m - g l) = (N • A - m) + g l := by abel
      rw [e]
      exact add_mem hN (coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (generator_mem_coneVanishingOn Q g hgQ l))
  intro b hb
  exact u5 hb

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

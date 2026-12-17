import Desingularization.SemistableReduction.SeriesFamilies.FreeLatticeProd
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c M : ℕ}

theorem isSplitWithOrderUnit_torificChartMonoid {Q : AddSubmonoid (Fin r → ℤ)} {a₀ : Fin r → ℤ} {wt : ExponentLattice r c →+ ℤ} {q : ℤ} {m₁ : ExponentLattice r c}
    (hfg : Q.FG) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (ha₀ : a₀ ∈ Q)
    (hunit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hM : 0 < M) (hq : q * wt (0, 0, 1) = M)
    (hm₁ : m₁ ∈ augmentedMonoid Q c) (hm₁2 : m₁.2.1 = 0) (hw₁ : wt m₁ = 1)
    (g : Fin M → ExponentLattice r c) (hgl : ∀ l, g l ∈ augmentedMonoid Q c ∧ wt (g l) = (l : ℕ)) :
    IsSplitWithOrderUnit (torificChartMonoid Q wt g) (a₀, 0, 0) ∧ ∀ a : wt.ker, (a : ExponentLattice r c) = (M • a₀, 0, -(q * wt (a₀, 0, 0))) →
      IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ torificChartMonoid Q wt g} a := by
  have hgQ : ∀ l, g l ∈ augmentedMonoid Q c := fun l => (hgl l).1
  have hg : ∀ l, wt (g l) = (l : ℕ) := fun l => (hgl l).2
  have hq' : q * wt (nu r c) = M := hq
  have hQtor : ∀ x : ExponentLattice r c, x ∈ torificChartMonoid Q wt g ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ torificationGeneratingMonoid Q wt g := fun _ => Iff.rfl
  have hAfree : ∀ i ∈ zeroExponentDirections g, ((a₀, 0, 0) : ExponentLattice r c).2.1 i = 0 := fun _ _ => rfl
  have hAQ2 : ((a₀, 0, 0) : ExponentLattice r c) ∈ torificationGeneratingMonoidFree Q wt g :=
    coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (mem_coneVanishingOn.2 ⟨ha₀, fun _ => le_refl _, fun _ _ => rfl⟩)
  have hunit2 := exists_nsmul_sub_mem_torificationGeneratingMonoidFree Q wt g hunit hgQ hm₁ hm₁2 hw₁
  refine ⟨?_, ?_⟩
  · let e : ExponentLattice r c ≃+ ↥(freeLattice g ⊓ ⊤) × ((zeroExponentDirections g) → ℤ) :=
      (AddSubgroup.topEquiv (G := ExponentLattice r c)).symm.trans (equivFreeLatticeProd wt g q hM ⊤ fun _ => trivial)
    have he1 : ∀ x, ((e x).1 : ExponentLattice r c) = projection wt g q hM x := fun _ => rfl
    have he2 : ∀ x j, (e x).2 j = x.2.1 j := fun _ _ => rfl
    refine isSplitWithOrderUnit_of_addSubgroup (freeLattice g ⊓ ⊤) e (torificationGeneratingMonoidFree Q wt g) (fun x hx => AddSubgroup.mem_inf.2 ⟨torificationGeneratingMonoidFree_le_freeLattice Q wt g x hx, trivial⟩)
      (torificationGeneratingMonoidFree_fg Q wt g q hM hfg hq') (fun x hx => exists_eq_sub_of_mem_freeLattice Q wt g hgen x (AddSubgroup.mem_inf.1 hx).1) _ ?_ _ ?_ ?_ ?_
    · intro x
      rw [hQtor]
      refine exists_congr fun n => and_congr_right fun _ => ?_
      rw [mem_torificationGeneratingMonoid_iff Q wt g q hM hgQ hg hq', he1]
      refine and_congr Iff.rfl ⟨fun h j => ?_, fun h i hi => ?_⟩
      · rw [he2]; exact h j j.2
      · have := h ⟨i, hi⟩; rwa [he2] at this
    · funext j; rw [he2]; rfl
    · rw [he1, projection_eq_self_of_coord_eq_zero wt g q hM hAfree]; exact hAQ2
    · intro b hb
      obtain ⟨N, hN⟩ := hunit2 b hb
      exact ⟨N, by rw [he1, projection_eq_self_of_coord_eq_zero wt g q hM hAfree]; exact hN⟩
  · intro a ha
    have hyK : ∀ j, basisVectorSubShifted wt g q hM j ∈ wt.ker := fun j => AddMonoidHom.mem_ker.2 (weight_basisVectorSubShifted wt g q hM hg hq' j)
    let e := equivFreeLatticeProd wt g q hM wt.ker hyK
    have he1 : ∀ x, ((e x).1 : ExponentLattice r c) = projection wt g q hM x := fun _ => rfl
    have he2 : ∀ x j, (e x).2 j = (x : ExponentLattice r c).2.1 j := fun _ _ => rfl
    have hafree : ∀ i ∈ zeroExponentDirections g, (a : ExponentLattice r c).2.1 i = 0 := by intro i _; rw [ha]; rfl
    let P := torificationGeneratingMonoidFree Q wt g ⊓ wt.ker.toAddSubmonoid
    have hνQ2 : nu r c ∈ torificationGeneratingMonoidFree Q wt g := coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (nu_mem_coneVanishingOn Q _)
    have hνQ2' : -nu r c ∈ torificationGeneratingMonoidFree Q wt g := coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (neg_nu_mem_coneVanishingOn Q _)
    refine isSplitWithOrderUnit_of_addSubgroup (freeLattice g ⊓ wt.ker) e P
      (fun x hx => AddSubgroup.mem_inf.2 ⟨torificationGeneratingMonoidFree_le_freeLattice Q wt g x (AddSubmonoid.mem_inf.1 hx).1, (AddSubmonoid.mem_inf.1 hx).2⟩)
      (fg_inf_ker _ (torificationGeneratingMonoidFree_fg Q wt g q hM hfg hq') wt (nu r c) hνQ2 hνQ2' q M hq' hM) ?_ _ ?_ _ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxH, hxK⟩ := AddSubgroup.mem_inf.1 hx
      have hxc : x ∈ AddSubgroup.closure ((torificationGeneratingMonoidFree Q wt g : AddSubmonoid (ExponentLattice r c)) : Set (ExponentLattice r c)) := by
        obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_sub_of_mem_freeLattice Q wt g hgen x hxH
        exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
      obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := exists_sub_eq_of_weight_eq_zero _ wt (nu r c) hνQ2 hνQ2' q M hq' hM hxc
        (AddMonoidHom.mem_ker.1 hxK)
      exact ⟨a, AddSubmonoid.mem_inf.2 ⟨ha, AddMonoidHom.mem_ker.2 ha0⟩, b,
        AddSubmonoid.mem_inf.2 ⟨hb, AddMonoidHom.mem_ker.2 hb0⟩, rfl⟩
    · intro x
      show ((x : ExponentLattice r c) ∈ torificChartMonoid Q wt g) ↔ _
      rw [hQtor]
      refine exists_congr fun n => and_congr_right fun _ => ?_
      rw [mem_torificationGeneratingMonoid_iff Q wt g q hM hgQ hg hq']
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨AddSubmonoid.mem_inf.2 ⟨h1, (AddSubgroup.mem_inf.1 (e (n • x)).1.2).2⟩, fun j => ?_⟩
        rw [he2]; exact h2 j j.2
      · rintro ⟨h1, h2⟩
        refine ⟨(AddSubmonoid.mem_inf.1 h1).1, fun i hi => ?_⟩
        have := h2 ⟨i, hi⟩; rwa [he2] at this
    · funext j; rw [he2]; exact hafree j j.2
    · rw [he1, projection_eq_self_of_coord_eq_zero wt g q hM hafree]
      refine AddSubmonoid.mem_inf.2 ⟨coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (mem_coneVanishingOn.2 ⟨?_, fun j => ?_, fun j _ => ?_⟩), a.2⟩
      · rw [ha]; exact Q.nsmul_mem ha₀ M
      · rw [ha]; exact le_refl _
      · rw [ha]; rfl
    · intro b hb
      obtain ⟨hb1, hb2⟩ := AddSubmonoid.mem_inf.1 hb
      obtain ⟨N, hN⟩ := hunit2 b hb1
      refine ⟨N, ?_⟩
      rw [he1, projection_eq_self_of_coord_eq_zero wt g q hM hafree]
      have hk : N • (a : ExponentLattice r c) - b ∈ wt.ker := sub_mem (AddSubgroup.nsmul_mem _ a.2 N) hb2
      refine AddSubmonoid.mem_inf.2 ⟨?_, hk⟩
      have hMA : M • ((a₀, 0, 0) : ExponentLattice r c) = (a₀, 0, 0) + (M - 1) • ((a₀, 0, 0) : ExponentLattice r c) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, succ_nsmul']
      have ha' : (a : ExponentLattice r c) = M • ((a₀, 0, 0) : ExponentLattice r c) + (-(q * wt (a₀, 0, 0))) • nu r c := by
        rw [ha]; ext <;> simp [nu]
      have : N • (a : ExponentLattice r c) - b = (N • ((a₀, 0, 0) : ExponentLattice r c) - b) + N • ((M - 1) • ((a₀, 0, 0) : ExponentLattice r c)) +
          N • ((-(q * wt (a₀, 0, 0))) • nu r c) := by
        rw [ha', hMA, smul_add, smul_add]; abel
      rw [this]
      exact add_mem (add_mem hN (AddSubmonoid.nsmul_mem _ (AddSubmonoid.nsmul_mem _ hAQ2 _) _))
        (AddSubmonoid.nsmul_mem _ (coneVanishingOn_le_torificationGeneratingMonoidFree Q wt g (zsmul_nu_mem_coneVanishingOn Q _ _)) _)

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

import Desingularization.SemistableReduction.SeriesFamilies.SplitWithOrderUnit
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c : ℕ}

def nu (r c : ℕ) : ExponentLattice r c := (0, 0, 1)

def regularBasisVector (r : ℕ) {c : ℕ} (j : Fin c) : ExponentLattice r c := (0, Pi.single j 1, 0)

def coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (F : Set (Fin c)) : AddSubmonoid (ExponentLattice r c) where
  carrier := {x | x ∈ augmentedMonoid Q c ∧ ∀ j ∈ F, x.2.1 j = 0}
  zero_mem' := ⟨⟨Q.zero_mem, fun _ => le_refl _⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨⟨ha1, ha2⟩, ha3⟩ ⟨⟨hb1, hb2⟩, hb3⟩
    refine ⟨⟨Q.add_mem ha1 hb1, fun j => ?_⟩, fun j hj => ?_⟩
    · show 0 ≤ a.2.1 j + b.2.1 j; linarith [ha2 j, hb2 j]
    · show a.2.1 j + b.2.1 j = 0; rw [ha3 j hj, hb3 j hj, add_zero]

theorem mem_coneVanishingOn {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin c)} {x : ExponentLattice r c} :
    x ∈ coneVanishingOn Q c F ↔ x.1 ∈ Q ∧ (∀ j, 0 ≤ x.2.1 j) ∧ ∀ j ∈ F, x.2.1 j = 0 := by
  show (x.1 ∈ Q ∧ ∀ j, 0 ≤ x.2.1 j) ∧ _ ↔ _; exact and_assoc

theorem nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) : nu r c ∈ coneVanishingOn Q c F :=
  mem_coneVanishingOn.2 ⟨Q.zero_mem, fun _ => le_refl _, fun _ _ => rfl⟩

theorem neg_nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) : -nu r c ∈ coneVanishingOn Q c F :=
  mem_coneVanishingOn.2 ⟨by simp [nu], fun _ => by simp [nu], fun _ _ => by simp [nu]⟩

theorem eq_add_sum_nsmul_regularBasisVector (x : ExponentLattice r c) (h : ∀ j, 0 ≤ x.2.1 j) :
    x = ((x.1, 0, 0) : ExponentLattice r c) + (∑ j, (x.2.1 j).toNat • regularBasisVector r j) + x.2.2 • nu r c := by
  ext
  · simp [regularBasisVector, nu, Prod.fst_sum]
  · rename_i j
    simp [regularBasisVector, nu, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, h j]
  · simp [regularBasisVector, nu, Prod.snd_sum]

theorem coneVanishingOn_fg {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (F : Set (Fin c)) : (coneVanishingOn Q c F).FG := by
  classical
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  rw [AddSubmonoid.fg_iff]
  let emb : (Fin r → ℤ) → ExponentLattice r c := fun a => (a, 0, 0)
  let G : Set (ExponentLattice r c) := emb '' (s : Set (Fin r → ℤ)) ∪ (regularBasisVector r '' {j | j ∉ F}) ∪ {nu r c, -nu r c}
  refine ⟨G, le_antisymm ?_ ?_, ?_⟩
  · rw [AddSubmonoid.closure_le]
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩) | hx)
    · exact mem_coneVanishingOn.2 ⟨hs ▸ AddSubmonoid.subset_closure ha, fun _ => le_refl _, fun _ _ => rfl⟩
    · refine mem_coneVanishingOn.2 ⟨Q.zero_mem, fun j' => ?_, fun j' hj' => ?_⟩
      · simp only [regularBasisVector, Pi.single_apply]; split_ifs <;> norm_num
      · have : j' ≠ j := fun h => hj (h ▸ hj')
        simp [regularBasisVector, this]
    · rcases hx with rfl | rfl
      · exact nu_mem_coneVanishingOn Q F
      · exact neg_nu_mem_coneVanishingOn Q F
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_coneVanishingOn.1 hx
    have hemb : ∀ a ∈ Q, emb a ∈ AddSubmonoid.closure G := by
      intro a ha; rw [← hs] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem a ha => exact AddSubmonoid.subset_closure (Or.inl (Or.inl ⟨a, ha, rfl⟩))
      | zero => exact zero_mem _
      | add a b _ _ ha hb =>
        have : emb (a + b) = emb a + emb b := by simp [emb]
        rw [this]; exact add_mem ha hb
    have hn1 : nu r c ∈ AddSubmonoid.closure G := AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))
    have hn2 : -nu r c ∈ AddSubmonoid.closure G := AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))
    rw [eq_add_sum_nsmul_regularBasisVector x h2]
    refine add_mem (add_mem (hemb _ h1) (AddSubmonoid.sum_mem _ fun j _ => ?_)) (zsmul_mem_of_neg_mem hn1 hn2 _)
    by_cases hj : j ∈ F
    · rw [h3 j hj]; simp
    · exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (show regularBasisVector r j ∈ G from Or.inl (Or.inr (Set.mem_image_of_mem (regularBasisVector r) hj)))) _
  · exact ((s.finite_toSet.image _).union ((Set.toFinite _).image _)).union (Set.toFinite _)

theorem exists_sub_eq_of_coord_eq_zero {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (F : Set (Fin c)) (x : ExponentLattice r c) (hx : ∀ j ∈ F, x.2.1 j = 0) :
    ∃ a ∈ coneVanishingOn Q c F, ∃ b ∈ coneVanishingOn Q c F, x = a - b := by
  obtain ⟨a1, ha1, b1, hb1, h1⟩ := exists_sub_eq_of_mem_closure (P := Q) (x := x.1) (by rw [hgen]; trivial)
  refine ⟨(a1, fun j => max (x.2.1 j) 0, x.2.2),
    mem_coneVanishingOn.2 ⟨ha1, fun j => le_max_right _ _, fun j hj => by simp [hx j hj]⟩,
    (b1, fun j => max (-x.2.1 j) 0, 0),
    mem_coneVanishingOn.2 ⟨hb1, fun j => le_max_right _ _, fun j hj => by simp [hx j hj]⟩, ?_⟩
  ext
  · simp [h1]
  · simp
  · simp

theorem mem_augmentedMonoid_of_nsmul_mem {Q : AddSubmonoid (Fin r → ℤ)} (hsat : IsSaturated Q) (x : ExponentLattice r c) (m : ℕ) (hm : 0 < m)
    (h : m • x ∈ augmentedMonoid Q c) : x ∈ augmentedMonoid Q c := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hsat _ m hm h1, fun j => ?_⟩
  have := h2 j
  change 0 ≤ m • x.2.1 j at this
  rw [nsmul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).1 this

theorem mem_augmentedMonoid_of_mem_coneVanishingOn {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin c)} {x : ExponentLattice r c} (h : x ∈ coneVanishingOn Q c F) :
    x ∈ augmentedMonoid Q c := ⟨(mem_coneVanishingOn.1 h).1, (mem_coneVanishingOn.1 h).2.1⟩

theorem exists_finite_weight_representatives {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (wt : ExponentLattice r c →+ ℤ) (q : ℤ) (M : ℕ)
    (hq : q * wt (0, 0, 1) = M) (hM : 0 < M) (l : ℤ) :
    ∃ S : Set (ExponentLattice r c), S.Finite ∧ (∀ s ∈ S, s ∈ augmentedMonoid Q c ∧ wt s = l) ∧
      ∀ m ∈ augmentedMonoid Q c, wt m = l → ∃ s ∈ S, m - s ∈ augmentedMonoid Q c := by
  obtain ⟨G, -, hG, hS⟩ := exists_finite_fiber_representatives (coneVanishingOn Q c ∅) (coneVanishingOn_fg hfg ∅) wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
  obtain ⟨S, hSf, hSP, hSm⟩ := hS l
  refine ⟨S, hSf, fun s hs => ⟨mem_augmentedMonoid_of_mem_coneVanishingOn (hSP s hs).1, (hSP s hs).2⟩, fun m hm hml => ?_⟩
  obtain ⟨s, hs, hms⟩ := hSm m (mem_coneVanishingOn.2 ⟨hm.1, hm.2, fun _ h => h.elim⟩) hml
  refine ⟨s, hs, ?_⟩
  have : AddSubmonoid.closure G ≤ coneVanishingOn Q c ∅ := AddSubmonoid.closure_le.2 fun x hx => (hG x hx).1
  exact mem_augmentedMonoid_of_mem_coneVanishingOn (this hms)

theorem exists_isSplitWithOrderUnit_ker {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG) (hsat : IsSaturated Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (wt : ExponentLattice r c →+ ℤ) (q : ℤ) (M : ℕ)
    (hq : q * wt (0, 0, 1) = M) (hM : 0 < M) :
    ∃ a : wt.ker, IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ augmentedMonoid Q c} a := by
  let P := coneVanishingOn Q c ∅ ⊓ wt.ker.toAddSubmonoid
  have hPfg : P.FG := fg_inf_ker _ (coneVanishingOn_fg hfg ∅) wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
  obtain ⟨u, huP, hu⟩ := exists_nsmul_sub_mem P hPfg
  have huk : u ∈ wt.ker := (AddSubmonoid.mem_inf.1 huP).2
  let e : wt.ker ≃+ wt.ker × (Fin 0 → ℤ) := AddEquiv.prodUnique.symm
  have he : ∀ y, (e y).1 = y := fun y => rfl
  refine ⟨⟨u, huk⟩, isSplitWithOrderUnit_of_addSubgroup wt.ker e P (fun x hx => (AddSubmonoid.mem_inf.1 hx).2) hPfg ?_ _ ?_ _
    (Subsingleton.elim _ _) huP hu⟩
  · intro x hx
    have hxc : x ∈ AddSubgroup.closure ((coneVanishingOn Q c ∅ : AddSubmonoid (ExponentLattice r c)) : Set (ExponentLattice r c)) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_sub_eq_of_coord_eq_zero hgen ∅ x (fun _ h => h.elim)
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
    obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := exists_sub_eq_of_weight_eq_zero _ wt (nu r c) (nu_mem_coneVanishingOn Q ∅) (neg_nu_mem_coneVanishingOn Q ∅) q M hq hM
      hxc (AddMonoidHom.mem_ker.1 hx)
    exact ⟨a, AddSubmonoid.mem_inf.2 ⟨ha, AddMonoidHom.mem_ker.2 ha0⟩, b,
      AddSubmonoid.mem_inf.2 ⟨hb, AddMonoidHom.mem_ker.2 hb0⟩, rfl⟩
  · intro x
    constructor
    · intro hx
      refine ⟨1, one_pos, ?_, fun j => j.elim0⟩
      rw [one_smul, he]
      exact AddSubmonoid.mem_inf.2 ⟨mem_coneVanishingOn.2 ⟨hx.1, hx.2, fun _ h => h.elim⟩, x.2⟩
    · rintro ⟨m, hm, hP, -⟩
      rw [he] at hP
      obtain ⟨h1, -⟩ := AddSubmonoid.mem_inf.1 hP
      exact mem_augmentedMonoid_of_nsmul_mem hsat _ m hm (mem_augmentedMonoid_of_mem_coneVanishingOn h1)

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

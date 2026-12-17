import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceLatticeConditions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_eq_sub_of_mem_closure {A : Type*} [AddCommGroup A] (M : AddSubmonoid A) (g : A) (hg : g ∈ AddSubgroup.closure (M : Set A)) :
    ∃ x ∈ M, ∃ y ∈ M, g = x - y := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, M.zero_mem, by simp⟩
  | zero => exact ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    obtain ⟨x', hx', y', hy', rfl⟩ := hw
    exact ⟨x + x', M.add_mem hx hx', y + y', M.add_mem hy hy', by abel⟩
  | neg v _ hv =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    exact ⟨y, hy, x, hx, by abel⟩

theorem exists_saturated_lattice_embedding_of_fg_saturated {r : ℕ} (M : AddSubmonoid (Fin r → ℤ)) (hfg : M.FG)
    (hsat : ∀ g ∈ AddSubgroup.closure (M : Set (Fin r → ℤ)), ∀ n : ℕ, 0 < n → n • g ∈ M → g ∈ M) :
    ∃ (r' : ℕ) (lam : (Fin r → ℤ) → (Fin r' → ℤ)) (Q : AddSubmonoid (Fin r' → ℤ)), Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
      AddSubgroup.closure (Q : Set (Fin r' → ℤ)) = ⊤ ∧ (∀ a ∈ M, lam a ∈ Q) ∧ (∀ v ∈ Q, ∃ a ∈ M, lam a = v) ∧
      (∀ a ∈ M, ∀ b ∈ M, lam (a + b) = lam a + lam b) ∧ (∀ a ∈ M, ∀ b ∈ M, lam a = lam b → a = b) := by
  classical
  set G := AddSubgroup.closure (M : Set (Fin r → ℤ)) with hG
  obtain ⟨r', bG⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) G.toIntSubmodule
  have hmem : ∀ a, a ∈ G → a ∈ G.toIntSubmodule := fun a h => h
  let ψ : (Fin r → ℤ) → (Fin r' → ℤ) := fun a => if h : a ∈ G then ⇑(bG.repr ⟨a, hmem a h⟩) else 0
  have hψ : ∀ a (h : a ∈ G), ψ a = ⇑(bG.repr ⟨a, hmem a h⟩) := fun a h => dif_pos h
  have hMG : ∀ a ∈ M, a ∈ G := fun a ha => AddSubgroup.subset_closure ha
  have hadd : ∀ a ∈ G, ∀ b ∈ G, ψ (a + b) = ψ a + ψ b := by
    intro a ha b hb
    rw [hψ _ (G.add_mem ha hb), hψ _ ha, hψ _ hb, ← Finsupp.coe_add, ← map_add]
    rfl
  have hsub : ∀ a ∈ G, ∀ b ∈ G, ψ (a - b) = ψ a - ψ b := by
    intro a ha b hb
    have := hadd (a - b) (G.sub_mem ha hb) b hb
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hsmul : ∀ a ∈ G, ∀ n : ℕ, ψ (n • a) = n • ψ a := by
    intro a ha n
    rw [hψ _ (G.nsmul_mem ha n), hψ _ ha, ← Finsupp.coe_smul, ← map_nsmul]
    rfl
  have hinj : ∀ a ∈ G, ∀ b ∈ G, ψ a = ψ b → a = b := by
    intro a ha b hb h
    rw [hψ _ ha, hψ _ hb] at h
    have := bG.repr.injective (DFunLike.coe_injective h)
    exact congrArg Subtype.val this
  have hsurj : ∀ v : Fin r' → ℤ, ∃ a ∈ G, ψ a = v := by
    intro v
    let x := bG.repr.symm (Finsupp.equivFunOnFinite.symm v)
    refine ⟨x.1, x.2, ?_⟩
    rw [hψ _ (x.2)]
    show ⇑(bG.repr x) = v
    simp [x]
  have h0 : ψ 0 = 0 := by
    have := hadd 0 G.zero_mem 0 G.zero_mem
    rw [add_zero] at this
    exact left_eq_add.1 this
  obtain ⟨S, hS, -⟩ := hfg.exists_minimal_closure_eq
  let Q : AddSubmonoid (Fin r' → ℤ) := AddSubmonoid.closure (ψ '' (S : Set (Fin r → ℤ)))
  have hQ : ∀ v, v ∈ Q ↔ ∃ a ∈ M, ψ a = v := by
    intro v
    constructor
    · intro hv
      induction hv using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, hS ▸ AddSubmonoid.subset_closure ha, rfl⟩
      | zero => exact ⟨0, M.zero_mem, h0⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, M.add_mem ha hb, hadd a (hMG a ha) b (hMG b hb)⟩
    · rintro ⟨a, ha, rfl⟩
      rw [← hS] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure ⟨x, hx, rfl⟩
      | zero => rw [h0]; exact Q.zero_mem
      | add x y hx hy ihx ihy =>
        rw [hadd x (hMG x (hS ▸ hx)) y (hMG y (hS ▸ hy))]
        exact Q.add_mem ihx ihy
  refine ⟨r', ψ, Q, (AddSubmonoid.fg_iff Q).2 ⟨_, rfl, S.finite_toSet.image ψ⟩, ?_, ?_, fun a ha => (hQ _).2 ⟨a, ha, rfl⟩,
    fun v hv => (hQ v).1 hv, fun a ha b hb => hadd a (hMG a ha) b (hMG b hb), fun a ha b hb => hinj a (hMG a ha) b (hMG b hb)⟩
  · intro v n hn hv
    obtain ⟨g, hg, rfl⟩ := hsurj v
    obtain ⟨a, ha, hav⟩ := (hQ _).1 hv
    rw [← hsmul g hg n] at hav
    have := hinj a (hMG a ha) (n • g) (G.nsmul_mem hg n) hav
    exact (hQ _).2 ⟨g, hsat g hg n hn (this ▸ ha), rfl⟩
  · refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨g, hg, rfl⟩ := hsurj v
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_sub_of_mem_closure M g hg
    rw [hsub x (hMG x hx) y (hMG y hy)]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ((hQ _).2 ⟨x, hx, rfl⟩))
      (AddSubgroup.subset_closure ((hQ _).2 ⟨y, hy, rfl⟩))

end Desingularization.SemistableReduction.LevelIdeals

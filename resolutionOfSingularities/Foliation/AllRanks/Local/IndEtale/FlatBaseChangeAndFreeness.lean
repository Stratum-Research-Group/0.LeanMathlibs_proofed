import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

open TensorProduct

theorem ker_baseChange_of_flat {O : Type u} {O' : Type v} [CommRing O] [CommRing O'] [Algebra O O']
    [Module.Flat O O'] {M : Type w} [AddCommGroup M] [Module O M] {N : Type*} [AddCommGroup N] [Module O N]
    (f : M →ₗ[O] N) : (LinearMap.ker f).baseChange O' = LinearMap.ker (f.baseChange O') := by
  have := Module.Flat.ker_lTensor_eq (R := O) (S := O') O' f
  rw [Submodule.baseChange]
  exact this.symm

theorem flatBaseChangeKernelInter : Foliation.AllRanks.Local.IndEtale.FlatBaseChangeKernelInter.{u, v, w} := by
  intro O O' _ _ _ _ M _ _ N _ _
  refine ⟨fun N₁ N₂ => ?_, fun f => Foliation.AllRanks.Local.IndEtale.ker_baseChange_of_flat f⟩
  apply le_antisymm
  · exact le_inf (Submodule.baseChange_mono _ inf_le_left) (Submodule.baseChange_mono _ inf_le_right)
  ·
    rintro x ⟨hx1, hx2⟩
    obtain ⟨y, rfl⟩ := hx1
    let π : N₁ →ₗ[O] M ⧸ N₂ := N₂.mkQ ∘ₗ N₁.subtype
    have hker2 : N₂.baseChange O' = LinearMap.ker (N₂.mkQ.baseChange O') := by
      rw [← Foliation.AllRanks.Local.IndEtale.ker_baseChange_of_flat, Submodule.ker_mkQ]
    have hy : π.baseChange O' y = 0 := by
      rw [hker2] at hx2
      simp only [π, LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact hx2
    have hy' : y ∈ (LinearMap.ker π).baseChange O' := by
      rw [Foliation.AllRanks.Local.IndEtale.ker_baseChange_of_flat]; exact hy
    obtain ⟨z, rfl⟩ := hy'

    let ι : LinearMap.ker π →ₗ[O] (N₁ ⊓ N₂ : Submodule O M) :=
      { toFun := fun a => ⟨(a.1 : M), a.1.2, by
            have := a.2; simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, Submodule.subtype_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this; exact this⟩
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
    have hcomp : N₁.subtype ∘ₗ (LinearMap.ker π).subtype = (N₁ ⊓ N₂).subtype ∘ₗ ι := by
      ext a; rfl
    refine ⟨ι.baseChange O' z, ?_⟩
    show ((N₁ ⊓ N₂).subtype.baseChange O') (ι.baseChange O' z) =
      (N₁.subtype.baseChange O') (((LinearMap.ker π).subtype.baseChange O') z)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← hcomp, LinearMap.baseChange_comp,
      LinearMap.comp_apply]

theorem freeOfFaithfullyFlatFree : Foliation.AllRanks.Local.IndEtale.FreeOfFaithfullyFlatFree.{u, v, w} := by
  intro O O' _ _ _ _ _ _ _ _ M _ _ _ hfree
  haveI : Module.FinitePresentation O M := Module.finitePresentation_of_finite O M
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective O O']
  let m := IsLocalRing.maximalIdeal O
  let g : O' ⊗[O] m →ₗ[O'] O' ⊗[O] O := m.subtype.baseChange O'
  have hg : Function.Injective g := by
    rw [show (g : O' ⊗[O] m → O' ⊗[O] O) = m.subtype.lTensor O' from
      LinearMap.baseChange_eq_ltensor _]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hgr : Function.Injective (g.rTensor (O' ⊗[O] M)) :=
    Module.Flat.rTensor_preserves_injective_linearMap g hg
  have key : ∀ t : O' ⊗[O] (m ⊗[O] M),
      AlgebraTensorModule.distribBaseChange O O' O M ((m.subtype.rTensor M).lTensor O' t) =
        (g.rTensor (O' ⊗[O] M)) (AlgebraTensorModule.distribBaseChange O O' m M t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul n x => simp [g, AlgebraTensorModule.distribBaseChange_tmul]
      | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  intro t₁ t₂ h
  apply (AlgebraTensorModule.distribBaseChange O O' m M).injective
  apply hgr
  rw [← key, ← key, h]

theorem exists_injective_free_of_torsionFree {O : Type u} [CommRing O] [IsDomain O] {M : Type w}
    [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.IsTorsionFree O M] :
    ∃ (N : Submodule O M) (_ : Module.Free O N) (j : M →ₗ[O] N), Function.Injective j := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := O) (M := M)
  have := exists_maximal_linearIndepOn O s
  let I : Set (Fin n) := this.choose
  obtain ⟨indepI : LinearIndependent O (s ∘ (fun x => x) : I → M), hI :
      ∀ i ∉ I, ∃ a : O, a ≠ 0 ∧ a • s i ∈ Submodule.span O (s '' I)⟩ := this.choose_spec
  let N := Submodule.span O (Set.range <| (s ∘ (fun x => x) : I → M))
  let sI_basis : Module.Basis I O N := Module.Basis.span indepI
  have exists_a : ∀ i : Fin n, ∃ a : O, a ≠ 0 ∧ a • s i ∈ N := by
    intro i
    by_cases hi : i ∈ I
    · refine ⟨1, zero_ne_one.symm, ?_⟩
      rw [_root_.one_smul]
      exact Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : I))
    · simpa [Set.image_eq_range s I] using! hI i hi
  choose a ha ha' using exists_a
  let A := ∏ i, a i
  have hA : A ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    simpa using! ha
  let φ : M →ₗ[O] M := LinearMap.lsmul O M A
  have hφ : Function.Injective φ := LinearMap.ker_eq_bot.mp (LinearMap.ker_lsmul hA)
  have hle : LinearMap.range φ ≤ N := by
    suffices ∀ i, φ (s i) ∈ N by
      rw [LinearMap.range_eq_map, ← hs, Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      apply this
    intro i
    calc
      (∏ j ∈ {i}ᶜ, a j) • a i • s i ∈ N := N.smul_mem _ (ha' i)
      _ = (∏ j, a j) • s i := by rw [Fintype.prod_eq_prod_compl_mul i, mul_smul]
  refine ⟨N, Module.Free.of_basis sI_basis, φ.codRestrict N (fun x => hle ⟨x, rfl⟩), ?_⟩
  intro x y hxy
  apply hφ
  have := congrArg Subtype.val hxy
  simpa using this

theorem torsionFreeFlatBaseChange : Foliation.AllRanks.Local.IndEtale.TorsionFreeFlatBaseChange.{u, v, w} := by
  intro O O' _ _ _ _ _ _ _ _ M _ _ _ htor
  haveI : Module.IsTorsionFree O M := (Submodule.isTorsionFree_iff_torsion_eq_bot).2 htor
  obtain ⟨N, hN, j, hj⟩ := Foliation.AllRanks.Local.IndEtale.exists_injective_free_of_torsionFree (O := O) (M := M)
  let j' : O' ⊗[O] M →ₗ[O'] O' ⊗[O] N := j.baseChange O'
  have hj' : Function.Injective j' := by
    rw [show (j' : O' ⊗[O] M → O' ⊗[O] N) = j.lTensor O' from LinearMap.baseChange_eq_ltensor _]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hj
  have htorN : Submodule.torsion O' (O' ⊗[O] N) = ⊥ := Module.Flat.torsion_eq_bot
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff x).1 hx
  apply hj'
  rw [map_zero]
  have : j' x ∈ Submodule.torsion O' (O' ⊗[O] N) :=
    (Submodule.mem_torsion_iff _).2 ⟨c, by rw [Submonoid.smul_def, ← LinearMap.map_smul, ← Submonoid.smul_def, hc, map_zero]⟩
  rw [htorN] at this
  exact this

end Foliation.AllRanks.Local.IndEtale

import Desingularization.WeakFactorization.GoodToricPoint.ExtendedMonoidSplitting
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.FreeFactorSplitting
open Desingularization.SemistableReduction.BallFamilies Desingularization.WeakFactorization.GoodToricPoint

variable {n f : ℕ} {jj : Fin f → Fin n} {uu : Fin f → (Fin n → ℤ)}

private lemma exists_addEquiv_fin_of_addSubgroup' {m : ℕ} (H : AddSubgroup (Fin m → ℤ)) :
    ∃ r : ℕ, Nonempty (H ≃+ (Fin r → ℤ)) := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) (AddSubgroup.toIntSubmodule H)
  exact ⟨r, ⟨b.equivFun.toAddEquiv⟩⟩

theorem split_extendedMonoid_with_free_factor (Q0 : AddSubmonoid (Fin n → ℤ)) (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0)
    (hfg : Q0.FG) (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0 → a ∈ Q0)
    (hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0) {a₀ : Fin n → ℤ} (ha₀ : a₀ ∈ Q0)
    (hunit : ∀ a ∈ Q0, ∃ N : ℕ, N • a₀ - a ∈ Q0) :
    ∃ (r : ℕ) (ψ : AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ)) ≃+ (Fin r → ℤ) × (Fin f → ℤ))
      (ι : (Fin r → ℤ) →+ (Fin n → ℤ)) (φ0 : AddSubgroup.closure (Q0 : Set (Fin n → ℤ)) ≃+ (Fin r → ℤ)),
      (Q0.comap ι).FG ∧ Desingularization.SemistableReduction.BallFamilies.IsSaturated (Q0.comap ι) ∧ AddSubgroup.closure ((Q0.comap ι : AddSubmonoid (Fin r → ℤ)) :
        Set (Fin r → ℤ)) = ⊤ ∧
      (∀ x, x ∈ {x : AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ)) | (x : Fin n → ℤ) ∈ extendedMonoid Q0 uu} ↔
        (ψ x).1 ∈ Q0.comap ι ∧ ∀ j, 0 ≤ (ψ x).2 j) ∧
      (ψ ⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩).2 = 0 ∧
      (ψ ⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩).1 ∈ Q0.comap ι ∧
      (∀ a ∈ Q0.comap ι, ∃ N : ℕ, N • (ψ ⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩).1 - a ∈
        Q0.comap ι) ∧
      (∀ y, ((ψ.symm (y, 0) : AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ))) : Fin n → ℤ) = ι y) ∧
      ∀ g, ι (φ0 g) = (g : Fin n → ℤ) := by
  classical
  set G0 := AddSubgroup.closure (Q0 : Set (Fin n → ℤ)) with hG0
  set E := AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ)) with hE
  obtain ⟨r, ⟨φ0⟩⟩ := exists_addEquiv_fin_of_addSubgroup' G0
  have hG0free : ∀ g ∈ G0, ∀ i, g (jj i) = 0 := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem x hx => exact hfree x hx
    | zero => intro i; rfl
    | add x y _ _ hx hy => intro i; simp [hx i, hy i]
    | neg x _ hx => intro i; simp [hx i]
  let ι : (Fin r → ℤ) →+ (Fin n → ℤ) := G0.subtype.comp φ0.symm.toAddMonoidHom
  have hι : ∀ g : G0, ι (φ0 g) = g := fun g => by simp [ι]
  have hιmem : ∀ y, ι y ∈ G0 := fun y => (φ0.symm y).2
  have hι_inj : Function.Injective ι := fun a b h => φ0.symm.injective (Subtype.ext h)
  have huE : ∀ i, uu i ∈ E := fun i =>
    AddSubgroup.subset_closure (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨i, rfl⟩))
  have hG0E : G0 ≤ E := AddSubgroup.closure_mono (fun x hx => AddSubmonoid.mem_sup_left hx)
  have hsumE : ∀ c : Fin f → ℤ, ∑ i, c i • uu i ∈ E := fun c =>
    AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (huE i) _)
  have hfp_sum : ∀ c : Fin f → ℤ, freeProjection jj uu (∑ i, c i • uu i) = 0 := by
    intro c
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [map_zsmul, freeProjection_unitVector hu, smul_zero])
  have hprojE : ∀ x ∈ E, freeProjection jj uu x ∈ G0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
      rw [map_add, freeProjection_of_free (hfree y hy),
        (freeProjection_eq_zero_of_mem_closure_unitVectors hu hz).1, add_zero]
      exact AddSubgroup.subset_closure hy
    | zero => rw [map_zero]; exact G0.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact G0.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact G0.neg_mem hx
  let ψ : E ≃+ (Fin r → ℤ) × (Fin f → ℤ) :=
    { toFun := fun x => (φ0 ⟨freeProjection jj uu x, hprojE x x.2⟩, fun i => (x : Fin n → ℤ) (jj i))
      invFun := fun p => ⟨ι p.1 + ∑ i, p.2 i • uu i, E.add_mem (hG0E (hιmem p.1)) (hsumE p.2)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp only [hι]
        rw [freeProjection_apply, sub_add_cancel]
      right_inv := by
        rintro ⟨y, c⟩
        have hfp : freeProjection jj uu (ι y + ∑ i, c i • uu i) = ι y := by
          rw [map_add, hfp_sum, add_zero, freeProjection_of_free (hG0free _ (hιmem y))]
        have h1 : (⟨freeProjection jj uu (ι y + ∑ i, c i • uu i),
            hprojE _ (E.add_mem (hG0E (hιmem y)) (hsumE c))⟩ : G0) = φ0.symm y :=
          Subtype.ext hfp
        refine Prod.ext ?_ ?_
        · show φ0 _ = y
          rw [h1, AddEquiv.apply_symm_apply]
        · funext i
          show (ι y + ∑ i, c i • uu i) (jj i) = c i
          rw [Pi.add_apply, hG0free _ (hιmem y) i, zero_add, sum_smul_unitVector_apply hu]
      map_add' := by
        intro x y
        refine Prod.ext ?_ ?_
        · show φ0 _ = φ0 _ + φ0 _
          rw [← map_add]
          congr 1
          apply Subtype.ext
          simp [map_add]
        · funext i
          simp }
  have hψ1 : ∀ x, ι (ψ x).1 = freeProjection jj uu x := fun x => hι _
  have hψ2 : ∀ x : E, (ψ x).2 = fun i => (x : Fin n → ℤ) (jj i) := fun x => rfl
  have hfpa : freeProjection jj uu a₀ = a₀ := freeProjection_of_free (hfree a₀ ha₀)
  have hQ0ι : ∀ s ∈ Q0, s ∈ Set.range ι := fun s hs =>
    ⟨φ0 ⟨s, AddSubgroup.subset_closure hs⟩, hι _⟩
  refine ⟨r, ψ, ι, φ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hι⟩
  · obtain ⟨S, hS, hfin⟩ := (AddSubmonoid.fg_iff Q0).1 hfg
    have hSfin : (ι ⁻¹' (S : Set (Fin n → ℤ))).Finite := hfin.preimage hι_inj.injOn
    refine (AddSubmonoid.fg_iff _).2 ⟨ι ⁻¹' S, ?_, hSfin⟩
    apply AddSubmonoid.map_injective_of_injective hι_inj
    rw [AddMonoidHom.map_mclosure, Set.image_preimage_eq_of_subset, hS, AddSubmonoid.map_comap_eq]
    · refine le_antisymm (fun x hx => ?_) inf_le_left
      exact ⟨hx, hQ0ι x hx⟩
    · intro s hs
      exact hQ0ι s (hS ▸ AddSubmonoid.subset_closure hs)
  · intro a m hm h
    show ι a ∈ Q0
    have h' : m • ι a ∈ Q0 := by
      have : ι (m • a) ∈ Q0 := h
      rwa [map_nsmul] at this
    exact hsat _ m hm h'
  · rw [eq_top_iff]
    intro y _
    have key : ∀ g (hg : g ∈ G0), φ0 ⟨g, hg⟩ ∈
        AddSubgroup.closure ((Q0.comap ι : AddSubmonoid (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
      intro g hg
      induction hg using AddSubgroup.closure_induction with
      | mem x hx =>
        apply AddSubgroup.subset_closure
        show ι (φ0 _) ∈ Q0
        rw [hι]
        exact hx
      | zero =>
        have : (⟨0, G0.zero_mem⟩ : G0) = 0 := rfl
        rw [this, map_zero]
        exact AddSubgroup.zero_mem _
      | add x y hx hy ihx ihy =>
        have : (⟨x + y, G0.add_mem hx hy⟩ : G0) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, map_add]
        exact AddSubgroup.add_mem _ ihx ihy
      | neg x hx ih =>
        have : (⟨-x, G0.neg_mem hx⟩ : G0) = -⟨x, hx⟩ := rfl
        rw [this, map_neg]
        exact AddSubgroup.neg_mem _ ih
    have := key _ (φ0.symm y).2
    rwa [Subtype.coe_eta, AddEquiv.apply_symm_apply] at this
  · intro x
    show _ ↔ ι (ψ x).1 ∈ Q0 ∧ _
    rw [hψ1, hψ2]
    exact mem_extendedMonoid_iff hu hfree _
  · rw [hψ2]
    funext i
    exact hfree a₀ ha₀ i
  · show ι _ ∈ Q0
    rw [hψ1]
    show freeProjection jj uu a₀ ∈ Q0
    rw [hfpa]
    exact ha₀
  · intro a ha
    obtain ⟨N, hN⟩ := hunit (ι a) ha
    refine ⟨N, ?_⟩
    show ι (N • _ - a) ∈ Q0
    rw [map_sub, map_nsmul, hψ1]
    show N • freeProjection jj uu a₀ - ι a ∈ Q0
    rw [hfpa]
    exact hN
  · intro y
    show ι y + ∑ i, (0 : Fin f → ℤ) i • uu i = ι y
    simp

end Desingularization.WeakFactorization.FreeFactorSplitting

import Foliation.Compat.FiniteGeneration.SubringAtlas
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
variable {K : Type u} [Field K] {r : ℕ} (c : SubringAtlas K r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
lemma nonemptyFinSubset_union_le_left (S T : NonemptyFinSubset r) : S.union T ≤ S := by
  show S.1 ⊆ S.1 ∪ T.1
  exact Finset.subset_union_left
lemma nonemptyFinSubset_union_le_right (S T : NonemptyFinSubset r) : S.union T ≤ T := by
  show T.1 ⊆ S.1 ∪ T.1
  exact Finset.subset_union_right
noncomputable def gluedInclusion (S : NonemptyFinSubset r) : Spec (CommRingCat.of (c.subring S)) ⟶ c.glued := colimit.ι c.specDiagram S
instance instIsOpenImmersionGluedInclusion (S : NonemptyFinSubset r) : IsOpenImmersion (gluedInclusion c S) := inferInstanceAs (IsOpenImmersion (colimit.ι c.specDiagram S))
lemma specMap_comp_gluedInclusion {S W : NonemptyFinSubset r} (h : W ≤ S) :
    Spec.map (CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le h))) ≫ gluedInclusion c S = gluedInclusion c W := by
  exact colimit.w c.specDiagram (homOfLE h)
lemma mem_range_gluedInclusion_union {S T : NonemptyFinSubset r} {x : c.glued} (hS : x ∈ Set.range (gluedInclusion c S))
    (hT : x ∈ Set.range (gluedInclusion c T)) : x ∈ Set.range (gluedInclusion c (S.union T)) := by
  obtain ⟨a, rfl⟩ := hS
  obtain ⟨b, hb⟩ := hT
  obtain ⟨k, fT, fS, (y : Spec (CommRingCat.of (c.subring k))), hyb, hya⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff c.specDiagram).mp hb
  have hk : k ≤ S.union T := by
    show S.1 ∪ T.1 ⊆ k.1
    exact Finset.union_subset fS.le fT.le
  refine ⟨Spec.map (CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le hk))) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, specMap_comp_gluedInclusion c hk, ← hya, ← specMap_comp_gluedInclusion c fS.le]
  exact Scheme.Hom.comp_apply _ _ y
lemma exists_lift_gluedInclusion_of_closedPoint_mem {R : CommRingCat.{u}} [IsLocalRing R] (f : Spec R ⟶ c.glued) (S : NonemptyFinSubset r)
    (hS : f (IsLocalRing.closedPoint R) ∈ Set.range (gluedInclusion c S)) :
    ∃ g : Spec R ⟶ Spec (CommRingCat.of (c.subring S)), g ≫ gluedInclusion c S = f := by
  refine ⟨IsOpenImmersion.lift (gluedInclusion c S) f ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open
    (gluedInclusion c S).isOpenEmbedding.isOpen_range hS
lemma exists_lift_gluedInclusion_of_local {R : CommRingCat.{u}} [IsLocalRing R] (f : Spec R ⟶ c.glued) :
    ∃ (S : NonemptyFinSubset r) (g : Spec R ⟶ Spec (CommRingCat.of (c.subring S))), g ≫ gluedInclusion c S = f := by
  obtain ⟨S, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective c.specDiagram (f (IsLocalRing.closedPoint R))
  exact ⟨S, exists_lift_gluedInclusion_of_closedPoint_mem c f S ⟨y, hy⟩⟩
lemma map_mem_of_map_mem_union_pieces (S T : NonemptyFinSubset r) {L : Type u} [CommRing L] (ψ : c.subring (S.union T) →+* L) (A : Subring L)
    (hS : ∀ x : c.subring S, ψ (Subring.inclusion (c.subring_le_of_le (nonemptyFinSubset_union_le_left S T)) x) ∈ A)
    (hT : ∀ x : c.subring T, ψ (Subring.inclusion (c.subring_le_of_le (nonemptyFinSubset_union_le_right S T)) x) ∈ A) :
    ∀ x, ψ x ∈ A := by
  intro x
  have key : c.subring S ⊔ c.subring T ≤ (A.comap ψ).map (c.subring (S.union T)).subtype := by
    refine sup_le ?_ ?_
    · intro y hy
      exact Subring.mem_map.mpr
        ⟨Subring.inclusion (c.subring_le_of_le (nonemptyFinSubset_union_le_left S T)) ⟨y, hy⟩, Subring.mem_comap.mpr (hS ⟨y, hy⟩), rfl⟩
    · intro y hy
      exact Subring.mem_map.mpr
        ⟨Subring.inclusion (c.subring_le_of_le (nonemptyFinSubset_union_le_right S T)) ⟨y, hy⟩, Subring.mem_comap.mpr (hT ⟨y, hy⟩), rfl⟩
  have hx : (x : K) ∈ c.subring S ⊔ c.subring T := by
    rw [← c.subring_union S T]; exact x.2
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.mp (key hx)
  have hxy : y = x := Subtype.ext hyx
  subst hxy
  exact Subring.mem_comap.mp hy
lemma inclusion_comp_specPreimage_eq {V L : CommRingCat.{u}} (α : V ⟶ L) {S W : NonemptyFinSubset r} (hWS : W ≤ S)
    (g : Spec V ⟶ Spec (CommRingCat.of (c.subring S))) (hh : Spec L ⟶ Spec (CommRingCat.of (c.subring W)))
    (e : hh ≫ gluedInclusion c W = Spec.map α ≫ g ≫ gluedInclusion c S) :
    CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le hWS)) ≫ Spec.preimage hh = Spec.preimage g ≫ α := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← cancel_mono (gluedInclusion c S),
    Category.assoc, Category.assoc, specMap_comp_gluedInclusion c hWS, e]
lemma eq_of_injective_comp_specPreimage {V L : Type u} [CommRing V] [CommRing L] (α : V →+* L) (hα : Function.Injective α)
    {S W : NonemptyFinSubset r} (hWS : W ≤ S)
    (g : Spec (.of V) ⟶ Spec (CommRingCat.of (c.subring S))) (hh : Spec (.of L) ⟶ Spec (CommRingCat.of (c.subring W)))
    (ψ' : c.subring W →+* V) (hψ' : ∀ x, α (ψ' x) = (Spec.preimage hh).hom x)
    (r : CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le hWS)) ≫ Spec.preimage hh =
      Spec.preimage g ≫ CommRingCat.ofHom α) :
    g ≫ gluedInclusion c S = Spec.map (CommRingCat.ofHom ψ') ≫ gluedInclusion c W := by
  have h1 : Spec.preimage g =
      CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le hWS)) ≫ CommRingCat.ofHom ψ' := by
    ext x
    apply hα
    change α ((Spec.preimage g).hom x) = α (ψ' (Subring.inclusion (c.subring_le_of_le hWS) x))
    rw [hψ']
    exact (congrArg (fun f => f.hom x) r).symm
  rw [← specMap_comp_gluedInclusion c hWS, ← Category.assoc, ← Spec.map_comp, ← h1, Spec.map_preimage]
lemma eq_of_specMap_injective_comp_eq {V L : Type u} [CommRing V] [IsLocalRing V] [CommRing L] [IsLocalRing L]
    (α : V →+* L) (hα : Function.Injective α) (l1 l2 : Spec (.of V) ⟶ c.glued)
    (h : Spec.map (CommRingCat.ofHom α) ≫ l1 = Spec.map (CommRingCat.ofHom α) ≫ l2) : l1 = l2 := by
  obtain ⟨S, g1, hg1⟩ := exists_lift_gluedInclusion_of_local c l1
  obtain ⟨T, g2, hg2⟩ := exists_lift_gluedInclusion_of_local c l2
  have hS : (Spec.map (CommRingCat.ofHom α) ≫ l1) (IsLocalRing.closedPoint (CommRingCat.of L)) ∈
      Set.range (gluedInclusion c S) :=
    ⟨(Spec.map (CommRingCat.ofHom α) ≫ g1) (IsLocalRing.closedPoint (CommRingCat.of L)), by
      rw [← hg1]; rfl⟩
  have hT : (Spec.map (CommRingCat.ofHom α) ≫ l1) (IsLocalRing.closedPoint (CommRingCat.of L)) ∈
      Set.range (gluedInclusion c T) :=
    ⟨(Spec.map (CommRingCat.ofHom α) ≫ g2) (IsLocalRing.closedPoint (CommRingCat.of L)), by
      rw [h, ← hg2]; rfl⟩
  obtain ⟨hh, hhh⟩ := exists_lift_gluedInclusion_of_closedPoint_mem c (Spec.map (CommRingCat.ofHom α) ≫ l1) (S.union T)
    (mem_range_gluedInclusion_union c hS hT)
  have r1 := inclusion_comp_specPreimage_eq c (CommRingCat.ofHom α) (nonemptyFinSubset_union_le_left S T) g1 hh (by rw [hhh, hg1])
  have r2 := inclusion_comp_specPreimage_eq c (CommRingCat.ofHom α) (nonemptyFinSubset_union_le_right S T) g2 hh (by rw [hhh, hg2, h])
  have hall : ∀ x, (Spec.preimage hh).hom x ∈ α.range := by
    refine map_mem_of_map_mem_union_pieces c S T (Spec.preimage hh).hom α.range ?_ ?_
    · intro x
      exact RingHom.mem_range.mpr ⟨(Spec.preimage g1).hom x, (congrArg (fun f => f.hom x) r1).symm⟩
    · intro x
      exact RingHom.mem_range.mpr ⟨(Spec.preimage g2).hom x, (congrArg (fun f => f.hom x) r2).symm⟩
  let e : V ≃+* α.range := RingEquiv.ofBijective α.rangeRestrict
    ⟨fun a b hab => hα (congrArg Subtype.val hab), α.rangeRestrict_surjective⟩
  let ψ' : c.subring (S.union T) →+* V := e.symm.toRingHom.comp ((Spec.preimage hh).hom.codRestrict α.range hall)
  have hψ' : ∀ x, α (ψ' x) = (Spec.preimage hh).hom x := by
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply ((Spec.preimage hh).hom.codRestrict α.range hall x))
  have e1 := eq_of_injective_comp_specPreimage c α hα (nonemptyFinSubset_union_le_left S T) g1 hh ψ' hψ' r1
  have e2 := eq_of_injective_comp_specPreimage c α hα (nonemptyFinSubset_union_le_right S T) g2 hh ψ' hψ' r2
  rw [← hg1, ← hg2, e1, e2]
theorem valuativeCriterionUniqueness_glued : ValuativeCriterion.Uniqueness (terminal.from c.glued) := by
  intro Sq
  constructor
  rintro ⟨l1, hl1, -⟩ ⟨l2, hl2, -⟩
  have := eq_of_specMap_injective_comp_eq c (algebraMap Sq.R Sq.K) (IsFractionRing.injective Sq.R Sq.K) l1 l2 (hl1.trans hl2.symm)
  subst this
  rfl
end Foliation.Compat.FiniteGeneration
theorem Foliation.Compat.FiniteGeneration.gluedIsSeparated : GluedIsSeparated.{u} := by
  intro K _ r c _ _ hN
  have : IsLocallyNoetherian c.glued := by
    rw [isLocallyNoetherian_iff_openCover (Scheme.IsLocallyDirected.openCover c.specDiagram)]
    intro i
    have := hN i
    exact inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of (c.subring i))))
  have : QuasiSeparated (terminal.from c.glued) :=
    (quasiSeparatedSpace_iff_quasiSeparated _).mp inferInstance
  exact ⟨IsSeparated.of_valuativeCriterion _ (valuativeCriterionUniqueness_glued c)⟩

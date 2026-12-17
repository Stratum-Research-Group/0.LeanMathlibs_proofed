import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.StalkIsoRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

theorem isIso_stalkMap_off_center {X X' : Scheme.{u}} {π : X' ⟶ X} {J : X.IdealSheafData}
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) (y : X') (hy : π y ∉ J.support) : IsIso (π.stalkMap y) := by
  have hiso : IsIso (π ∣_ J.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter X X' π J h
  have e := morphismRestrictStalkMap π J.support.compl ⟨y, hy⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (((isIso_iff_isIso_stalkMap (π ∣_ J.support.compl)).mp hiso).2 _)

theorem mem_nonRegularLocus_iff_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)] :
    x ∈ nonRegularLocus X ↔ f x ∈ nonRegularLocus Y := by
  simp only [nonRegularLocus, Set.mem_setOf_eq]
  exact not_congr ⟨isRegularLocalRing_image_of_isIso f x, isRegularLocalRing_of_isIso f x⟩

theorem image_nonRegularLocus_subset {X X' : Scheme.{u}} {π : X' ⟶ X} {J : X.IdealSheafData}
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) (hJ : (J.support : Set X) ⊆ nonRegularLocus X) :
    π.base '' nonRegularLocus X' ⊆ nonRegularLocus X := by
  rintro _ ⟨y, hy, rfl⟩
  by_contra hc
  have hnot : π y ∉ J.support := fun h' => hc (hJ h')
  haveI := isIso_stalkMap_off_center h y hnot
  exact hc ((mem_nonRegularLocus_iff_of_isIso π y).mp hy)

theorem exists_blowup_not_mem_image_nonRegularLocus (hclosedSing : IsClosedSingularLocusOfFiniteType.{u}) (hCB : BlowupCompIsBlowup.{u})
    (X : Scheme.{u}) [IsNoetherian X] (hexc : IsLocallyQuasiExcellent X) [IsReduced X]
    (J : X.IdealSheafData) (X' : Scheme.{u}) (π : X' ⟶ X) (hJ : (J.support : Set X) ⊆ nonRegularLocus X)
    (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) (Z : Set X) (hZ : π.base '' nonRegularLocus X' ⊆ Z)
    (x : X) (hmax : ∀ y ∈ Z, y ⤳ x → y = x)
    (hLoc : LocalResolutionProperty (X.presheaf.stalk x)) :
    ∃ (K : X.IdealSheafData) (X'' : Scheme.{u}) (π'' : X'' ⟶ X),
      (K.support : Set X) ⊆ nonRegularLocus X ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π'' K ∧ π''.base '' nonRegularLocus X'' ⊆ Z ∧
      x ∉ π''.base '' nonRegularLocus X'' ∧ IsClosed (π''.base '' nonRegularLocus X'') := by
  classical
  set g := X.fromSpecStalk x with hg
  have hgflat : Flat g := by
    have hex : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
      first
      | (obtain ⟨W, hW, hxW, -⟩ :=
            exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
         exact ⟨W, hW, hxW⟩)
      | (obtain ⟨W, hW, hxW, -⟩ := (Opens.isBasis_iff_nbhd.mp (isBasis_affineOpens X))
            (show x ∈ (⊤ : X.Opens) from trivial)
         exact ⟨W, hW, hxW⟩)
      | exact ⟨_, isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x)),
          X.affineCover.covers x⟩
      | exact ⟨_, isAffineOpen_opensRange (X.affineCover.map (X.affineCover.f x)),
          X.affineCover.covers x⟩
    obtain ⟨U, hU, hxU⟩ := hex
    rw [hg]
    first
    | rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
    | rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hU hxU]
    first
    | show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
    | unfold IsAffineOpen.fromSpecStalk
    letI := (X.presheaf.germ U x hxU).hom.toAlgebra
    haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    have hflat : (X.presheaf.germ U x hxU).hom.Flat := by
      first
      | exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      | exact IsLocalization.flat (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      | exact IsLocalization.flat (S := X.presheaf.stalk x)
          (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    haveI : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
      first
      | exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat
      | exact HasRingHomProperty.Spec_iff.mpr hflat
    infer_instance
  haveI : Flat g := hgflat
  haveI : QuasiCompact g := quasiCompact_fromSpecStalk X x
  haveI : LocallyOfFiniteType π := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπ
  have hSX' : IsClosed (nonRegularLocus X') := hclosedSing X X' π hexc
  set h := pullback.fst π g with hh
  set b := pullback.snd π g with hb'
  have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b (J.comap g) := isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hπ g
  haveI : IsReduced (pullback π g) := isReduced_of_isBlowupAlongIdealSheaf hb
  haveI : IsPreimmersion h := inferInstance
  haveI : Flat h := inferInstance
  have hsingS : nonRegularLocus (pullback π g) = h.base ⁻¹' nonRegularLocus X' := by
    ext p
    haveI := isIso_stalkMap_of_flat_of_isPreimmersion h p
    exact mem_nonRegularLocus_iff_of_isIso h p
  have hclS : IsClosed (nonRegularLocus (pullback π g)) := by
    rw [hsingS]; exact hSX'.preimage h.continuous
  have hcond : ∀ p, π (h p) = g (b p) := by
    intro p
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hfib : nonRegularLocus (pullback π g) ⊆ b.base ⁻¹' {IsLocalRing.closedPoint _} := by
    intro p hp
    rw [hsingS] at hp
    have h2 : π (h p) ∈ Z := hZ ⟨_, hp, rfl⟩
    have h4 : π (h p) ⤳ x := by
      rw [hcond]
      have hr : g (b p) ∈ Set.range (X.fromSpecStalk x) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at hr
      exact hr
    have h5 := hmax _ h2 h4
    apply g.isEmbedding.injective
    show g (b p) = g (IsLocalRing.closedPoint _)
    rw [← hcond, h5, hg, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨JS, S'', πS, hJS, hπS, hregS⟩ :=
    hLoc (pullback π g) b (J.comap g) hb inferInstance hclS hfib
  haveI : Mono h := inferInstance
  haveI : QuasiCompact h := inferInstance
  set J' := JS.map h with hJ'
  obtain ⟨X'', π', hπ'⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X' J'
  have hJ'sing : (J'.support : Set X') ⊆ nonRegularLocus X' := by
    rw [hJ', Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    refine closure_minimal ?_ hSX'
    rintro _ ⟨p, hp, rfl⟩
    have hp' := hJS hp
    rw [hsingS] at hp'
    exact hp'
  obtain ⟨K, hK, hKsupp⟩ := hCB X X' X'' π π' J J' hπ hπ'
  haveI : IsProper (π' ≫ π) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hK
  have hsingcl : IsClosed (nonRegularLocus X'') := hclosedSing X X'' (π' ≫ π) hexc
  have himg := image_nonRegularLocus_subset hπ hJ
  have hsing'' : ∀ w ∈ nonRegularLocus X'', π' w ∈ nonRegularLocus X' := by
    intro w hw
    by_cases hc : π' w ∈ J'.support
    · exact hJ'sing hc
    · haveI := isIso_stalkMap_off_center hπ' w hc
      exact (mem_nonRegularLocus_iff_of_isIso π' w).mp hw
  refine ⟨K, X'', π' ≫ π, ?_, hK, ?_, ?_, ?_⟩
  · intro t ht
    rcases hKsupp ht with h1 | ⟨y, hy, rfl⟩
    · exact hJ h1
    · exact himg ⟨y, hJ'sing hy, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hZ ⟨_, hsing'' w hw, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    have hbP : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π' h) JS := isBlowupAlongIdealSheaf_pullback_snd_of_map h JS hπ'
    obtain ⟨e, -⟩ := hbP.exists_iso hπS
    have hw' : w ∈ Set.range (pullback.fst π' h) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hh, Scheme.Pullback.range_fst,
        Set.mem_preimage, hg, Scheme.range_fromSpecStalk]
      show π (π' w) ⤳ x
      rw [← Scheme.Hom.comp_apply, hwx]
    obtain ⟨q, rfl⟩ := hw'
    haveI : IsPreimmersion (pullback.fst π' h) := inferInstance
    haveI : Flat (pullback.fst π' h) := inferInstance
    haveI := isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst π' h) q
    rw [← mem_nonRegularLocus_iff_of_isIso] at hw
    apply hw
    haveI : IsIso (e.hom.stalkMap q) := inferInstance
    exact isRegularLocalRing_of_isIso e.hom q (hregS _)
  · exact (π' ≫ π).isClosedMap _ hsingcl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

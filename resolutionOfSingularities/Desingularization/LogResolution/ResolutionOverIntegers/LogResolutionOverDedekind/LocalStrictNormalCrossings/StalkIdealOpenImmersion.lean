import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section

private theorem map_germ_ideal_congr {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

private theorem map_germ_ideal_affineBasicOpen {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have hgerm : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, hgerm]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem map_germ_ideal_eq {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [map_germ_ideal_affineBasicOpen I x V f hxV hxf,
    map_germ_ideal_affineBasicOpen I x U g hxU hxg]
  exact map_germ_ideal_congr I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) : stalkIdeal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  unfold stalkIdeal
  refine le_antisymm (iSup₂_le fun V hxV => le_of_eq (map_germ_ideal_eq I x V U hxV hx)) ?_
  exact le_iSup₂_of_le (f := fun (V : X.affineOpens) (hxV : x ∈ (V : X.Opens)) =>
    (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom) U hx le_rfl

private theorem germ_comp_appLE {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    germ_comp_appLE h U V e y hyV
  rw [stalkIdeal_eq_map_germ (I.comap h) y ⟨V, hV⟩ hyV,
    stalkIdeal_eq_map_germ I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

end

section

private theorem radical_map_eq_of_bijective {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) {I : Ideal R} (hI : I.radical = I) :
    (Ideal.map φ I).radical = Ideal.map φ I := by
  refine le_antisymm ?_ Ideal.le_radical
  intro y hy
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hy
  obtain ⟨z, rfl⟩ := hφ.2 y
  rw [← map_pow] at hm
  obtain ⟨w, hw, hw2⟩ := (Ideal.mem_map_iff_of_surjective φ hφ.2).mp hm
  have hz : z ^ m ∈ I := by
    have hwz : w = z ^ m := hφ.1 hw2
    rwa [hwz] at hw
  have hzI : z ∈ I := by
    rw [← hI]
    exact Ideal.mem_radical_iff.mpr ⟨m, hz⟩
  exact Ideal.mem_map_of_mem _ hzI

private theorem isIso_appLE_image {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (U : X.Opens)
    (e : U ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ U)) :
    IsIso (h.appLE (h ''ᵁ U) U e) := by
  rw [show h.appLE (h ''ᵁ U) U e = (h.appIso U).hom from (Scheme.Hom.appIso_hom' h U).symm]
  infer_instance

private theorem comap_ideal_radical_eq {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (I : Y'.IdealSheafData) (hI : I.radical = I) (V : X'.affineOpens) :
    ((I.comap h).ideal V).radical = (I.comap h).ideal V := by
  have hU : IsAffineOpen (h ''ᵁ V.1) := V.2.image_of_isOpenImmersion h
  have he : V.1 ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ V.1) :=
    le_of_eq (Scheme.Hom.preimage_image_eq h V.1).symm
  have : IsIso (h.appLE (h ''ᵁ V.1) V.1 he) := isIso_appLE_image h V.1 he
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I h ⟨h ''ᵁ V.1, hU⟩ V he]
  refine radical_map_eq_of_bijective _
    (ConcreteCategory.bijective_of_isIso (h.appLE (h ''ᵁ V.1) V.1 he)) ?_
  rw [← Scheme.IdealSheafData.radical_ideal, hI]

theorem comap_vanishingIdeal_of_isOpenImmersion {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (Z : TopologicalSpace.Closeds Y') (Z' : TopologicalSpace.Closeds X')
    (hZ' : (Z' : Set X') = h.base ⁻¹' (Z : Set Y')) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap h = Scheme.IdealSheafData.vanishingIdeal Z' := by
  have hZrad : (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    rfl
  have hrad : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap h := by
    refine Scheme.IdealSheafData.ext (funext fun V => ?_)
    rw [Scheme.IdealSheafData.radical_ideal]
    exact comap_ideal_radical_eq h _ hZrad V
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support = Z' := by
    refine SetLike.ext fun x => ?_
    simp only [Scheme.IdealSheafData.mem_support_comap]
    change h.base x ∈ (Z : Set Y') ↔ x ∈ (Z' : Set X')
    rw [hZ']
    rfl
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical := hrad.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support]
    _ = Scheme.IdealSheafData.vanishingIdeal Z' := by rw [hsupp]

theorem stalkIdeal_vanishingIdeal_of_isOpenImmersion {V Y : Scheme.{u}} (φ : V ⟶ Y) [IsOpenImmersion φ]
    (C : TopologicalSpace.Closeds Y) (C' : TopologicalSpace.Closeds V) (hC : (C' : Set V) = φ.base ⁻¹' (C : Set Y))
    (v : V) : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C') v =
      Ideal.map (φ.stalkMap v).hom (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C) (φ.base v)) := by
  rw [← comap_vanishingIdeal_of_isOpenImmersion φ C C' hC, stalkIdeal_comap]

theorem isIso_stalkMap_of_isOpenImmersion_restrict {X' Y : Scheme.{u}} (g : X' ⟶ Y) (Vb : X'.Opens) [IsOpenImmersion (Vb.ι ≫ g)]
    (x : X') (hx : x ∈ Vb) : IsIso (g.stalkMap x) := by
  let xV : Vb.toScheme := ⟨x, hx⟩
  have h1 : IsIso ((Vb.ι ≫ g).stalkMap xV) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (g.stalkMap (Vb.ι xV)) ((Vb.ι).stalkMap xV) inferInstance h1

theorem stalkIdeal_vanishingIdeal_of_inter_eq_preimage_inter {X' Y : Scheme.{u}} (g : X' ⟶ Y) (Vb : X'.Opens) [IsOpenImmersion (Vb.ι ≫ g)]
    (C : TopologicalSpace.Closeds Y) (C' : TopologicalSpace.Closeds X') (W : X'.Opens)
    (hW : (C' : Set X') ∩ W = g.base ⁻¹' (C : Set Y) ∩ W) (x : X') (hxV : x ∈ Vb) (hxW : x ∈ W) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C') x =
      Ideal.map (g.stalkMap x).hom (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C) (g.base x)) := by
  set W' : X'.Opens := Vb ⊓ W with hW'
  have hle : W' ≤ Vb := inf_le_left
  have hψ : IsOpenImmersion (W'.ι ≫ g) := by
    rw [← X'.homOfLE_ι hle, Category.assoc]; infer_instance
  let xW : W'.toScheme := ⟨x, hxV, hxW⟩
  let C'' : TopologicalSpace.Closeds W'.toScheme := preimageCloseds W'.ι C'
  have h1 := stalkIdeal_vanishingIdeal_of_isOpenImmersion W'.ι C' C'' rfl xW
  have hC'' : (C'' : Set W'.toScheme) = (W'.ι ≫ g).base ⁻¹' (C : Set Y) := by
    ext w
    have hw' : W'.ι w ∈ (W' : Set X') := by rw [← Scheme.Opens.range_ι]; exact Set.mem_range_self w
    have hwW : W'.ι w ∈ W := (TopologicalSpace.Opens.mem_inf.mp hw').2
    have := congrArg (fun s : Set X' => W'.ι w ∈ s) hW
    simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_preimage] at this
    change W'.ι w ∈ (C' : Set X') ↔ g (W'.ι w) ∈ (C : Set Y)
    constructor
    · intro h; exact (this.mp ⟨h, hwW⟩).1
    · intro h; exact (this.mpr ⟨h, hwW⟩).1
  have h2 := stalkIdeal_vanishingIdeal_of_isOpenImmersion (W'.ι ≫ g) C C'' hC'' xW
  have h2' : Ideal.map (W'.ι.stalkMap xW).hom (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C') (W'.ι xW)) =
      Ideal.map (g.stalkMap (W'.ι xW) ≫ W'.ι.stalkMap xW).hom
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal C) (g (W'.ι xW))) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact h1.symm.trans h2
  rw [CommRingCat.hom_comp, ← Ideal.map_map] at h2'
  have hiso : IsIso (W'.ι.stalkMap xW) := inferInstance
  have e1 : ∀ I : Ideal (X'.presheaf.stalk (W'.ι xW)),
      Ideal.map (inv (W'.ι.stalkMap xW)).hom (Ideal.map (W'.ι.stalkMap xW).hom I) = I := by
    intro I
    rw [Ideal.map_map, ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  have hinj : ∀ A B : Ideal (X'.presheaf.stalk (W'.ι xW)), Ideal.map (W'.ι.stalkMap xW).hom A =
      Ideal.map (W'.ι.stalkMap xW).hom B → A = B := by
    intro A B hAB
    calc A = Ideal.map (inv (W'.ι.stalkMap xW)).hom (Ideal.map (W'.ι.stalkMap xW).hom A) := (e1 A).symm
      _ = Ideal.map (inv (W'.ι.stalkMap xW)).hom (Ideal.map (W'.ι.stalkMap xW).hom B) := by rw [hAB]
      _ = B := e1 B
  exact hinj _ _ h2'

end

section

theorem strictTransform_inter_compl_preimage {W X : Scheme.{u}} (ν : W ⟶ X) (Z D : TopologicalSpace.Closeds X) :
    ((strictTransform ν (Z : Set X) (D : Set X) : TopologicalSpace.Closeds W) : Set W) ∩ (ν.base ⁻¹' (Z : Set X))ᶜ =
      ν.base ⁻¹' (D : Set X) ∩ (ν.base ⁻¹' (Z : Set X))ᶜ := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨closure_minimal (by intro y hy; exact hy.1) (D.2.preimage ν.base.hom.continuous) h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨subset_closure ⟨h1, h2⟩, h2⟩

theorem isOpenImmersion_restrict_of_isIso_desc {Y : Scheme.{u}} {ι : Type u} (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y)
    (U : Y.Opens) (hiso : IsIso ((Sigma.desc ν) ∣_ U)) (i : ι) : IsOpenImmersion ((ν i ⁻¹ᵁ U).ι ≫ ν i) := by
  rw [← morphismRestrict_ι]
  have e : Sigma.ι X i ≫ Sigma.desc ν = ν i := Sigma.ι_desc ν i
  have h : IsOpenImmersion ((Sigma.ι X i ≫ Sigma.desc ν) ∣_ U) := by
    rw [morphismRestrict_comp]
    haveI := hiso
    refine @IsOpenImmersion.comp _ _ _ _ _ ?_ inferInstance
    first
      | infer_instance
      | exact IsZariskiLocalAtTarget.restrict (P := @IsOpenImmersion) inferInstance _
  rw [e] at h
  infer_instance

theorem isStrictNormalCrossingsFamilyAt_strictTransform_of_not_mem (Y : Scheme.{u}) [IsNoetherian Y] (hred : IsReduced Y) (ι : Type u) [Finite ι]
    (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y) (hfin : ∀ i, IsFinite (ν i)) (hnorm : CohenStructureAndGRings.IsNormalizationFamily ν)
    (Z : TopologicalSpace.Closeds Y) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds Y)
    (i : ι) (x : X i) (hx : (ν i).base x ∉ (Z : Set Y)) (hD : IsStrictNormalCrossingsFamilyAt Y D ((ν i).base x)) :
    IsStrictNormalCrossingsFamilyAt (X i) (fun j => strictTransform (ν i) (Z : Set Y) (D j : Set Y)) x := by
  obtain ⟨hreg, n, r, e, hr, hI⟩ := hD
  obtain ⟨U, hyU, hiso⟩ :=
    CohenStructureAndGRings.normalizationIsoNearRegularPoint_of_sigmaDescIsFinite CohenStructureAndGRings.sigmaDescIsFinite Y hred ι X ν hfin hnorm ((ν i).base x) hreg
  have hOI : IsOpenImmersion ((ν i ⁻¹ᵁ U).ι ≫ ν i) := isOpenImmersion_restrict_of_isIso_desc X ν U hiso i
  have hxV : x ∈ ν i ⁻¹ᵁ U := hyU
  let Wo : (X i).Opens :=
    ⟨((ν i).base ⁻¹' (Z : Set Y))ᶜ, (Z.2.preimage (ν i).base.hom.continuous).isOpen_compl⟩
  have hxW : x ∈ Wo := hx
  have hσ : IsIso ((ν i).stalkMap x) := isIso_stalkMap_of_isOpenImmersion_restrict (ν i) (ν i ⁻¹ᵁ U) x hxV
  let eσ := (asIso ((ν i).stalkMap x)).commRingCatIsoToRingEquiv
  have hmem : ∀ j, x ∈ strictTransform (ν i) (Z : Set Y) (D j : Set Y) ↔ (ν i).base x ∈ D j := by
    intro j
    have := congrArg (fun s => x ∈ s) (strictTransform_inter_compl_preimage (ν i) Z (D j))
    simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage] at this
    constructor
    · intro h; exact (this.mp ⟨h, hx⟩).1
    · intro h; exact (this.mpr ⟨h, hx⟩).1
  have hideal : ∀ j, stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
      (strictTransform (ν i) (Z : Set Y) (D j : Set Y))) x =
      Ideal.map ((ν i).stalkMap x).hom
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (D j)) ((ν i).base x)) := fun j =>
    stalkIdeal_vanishingIdeal_of_inter_eq_preimage_inter (ν i) (ν i ⁻¹ᵁ U) (D j) _ Wo (strictTransform_inter_compl_preimage (ν i) Z (D j)) x hxV hxW
  refine ⟨CohenStructureAndGRings.isRegularNormalizationStalkOfRegular Y hred ι X ν hfin hnorm i x hreg, n, fun k => ((ν i).stalkMap x).hom (r k),
    ⟨fun j => e ⟨j.1, (hmem j.1).mp j.2⟩, fun a b hab => ?_⟩, ?_, fun j => ?_⟩
  · have := e.injective hab
    exact Subtype.ext (Subtype.mk.inj this)
  · refine ⟨?_, ?_⟩
    · rw [show (Set.range fun k => ((ν i).stalkMap x).hom (r k)) = ((ν i).stalkMap x).hom '' Set.range r from
        (Set.range_comp _ _), ← Ideal.map_span, hr.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal eσ
    · rw [hr.2]
      exact ringKrullDim_eq_of_ringEquiv eσ
  · have := hideal j.1
    rw [hI ⟨j.1, (hmem j.1).mp j.2⟩, Ideal.map_span, Set.image_singleton] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal

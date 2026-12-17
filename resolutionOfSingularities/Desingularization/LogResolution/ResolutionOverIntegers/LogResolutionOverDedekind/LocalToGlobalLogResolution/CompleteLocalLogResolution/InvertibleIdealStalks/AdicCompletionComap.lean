import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.AdicCompletionInvariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.LogResolutionCompletion

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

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

variable {R S : Type u} [CommRing R] [CommRing S]

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
set_option backward.isDefEq.respectTransparency false in
theorem sectionsRingHom_specMap_top (φ : R →+* S) :
    Desingularization.Blowup.sectionsRingHom (Spec.map (CommRingCat.ofHom φ)) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp φ := by
  ext r
  rw [Desingularization.Blowup.sectionsRingHom_apply, ← CommRingCat.comp_apply]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop] at h ⊢
  simp
  exact (congrArg (fun g => (CommRingCat.Hom.hom g) r) h).symm

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem comap_specIdealSheaf_specMap (φ : R →+* S) (I : Ideal R) :
    (Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φ)) = Desingularization.Blowup.specIdealSheaf (I.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Desingularization.Blowup.comap_specIdealSheaf_ideal, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map]
  exact congrArg (Ideal.map · I) (sectionsRingHom_specMap_top φ)

theorem idealSheafSpanSingleton_comap_specMap (φ : R →+* S) (r : R) : (idealSheafSpanSingleton r).comap (Spec.map (CommRingCat.ofHom φ)) = idealSheafSpanSingleton (φ r) := by
  rw [idealSheafSpanSingleton, idealSheafSpanSingleton, comap_specIdealSheaf_specMap, Ideal.map_span, Set.image_singleton]

end

theorem comap_comap_eq_of_comp_eq {X Y Z W : Scheme.{u}} {f1 : X ⟶ Y} {f2 : Y ⟶ W} {f3 : X ⟶ Z} {f4 : Z ⟶ W}
    (h : f1 ≫ f2 = f3 ≫ f4) (I : W.IdealSheafData) : (I.comap f2).comap f1 = (I.comap f4).comap f3 := by
  rw [← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp]

theorem isInvertibleAt_of_not_mem_support {T : Scheme.{u}} (I : T.IdealSheafData) (y : T) (hy : y ∉ (I.support : Set T)) : IsInvertibleAt I y := by
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem y
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hU, Scheme.mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨f, hf, hyf⟩ := hy
  have hu : IsUnit (T.presheaf.germ U.1 y hU f) := by
    by_contra hn
    exact (germ_mem_maximalIdeal_iff_not_mem_basicOpen U.1 y hU f).1 ((mem_maximalIdeal _).2 hn) hyf
  have htop : stalkIdeal I y = ⊤ := by
    rw [stalkIdeal_eq_map_germ I y U hU]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu
  exact ⟨1, one_mem _, by rw [htop, Ideal.span_singleton_one]⟩

theorem stalkIdeal_comap_idealSheafSpanSingleton {A : Type u} [CommRing A] {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of A)) (π : A) (U : T.affineOpens)
    (y : T) (hy : y ∈ U.1) : stalkIdeal ((idealSheafSpanSingleton π).comap b) y = Ideal.span {T.presheaf.germ U.1 y hy (sectionsRingHom b U.1 π)} := by
  rw [stalkIdeal_eq_map_germ _ y U hy, idealSheafSpanSingleton_comap_ideal, Ideal.map_span, Set.image_singleton]

theorem not_isUnit_germ_sectionsRingHom {A : Type u} [CommRing A] {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of A)) (π : A) (U : T.affineOpens)
    (y : T) (hy : y ∈ U.1) (hv : b.base y ∈ zeroLocus π) : ¬ IsUnit (T.presheaf.germ U.1 y hy (sectionsRingHom b U.1 π)) := by
  have h1 := (germ_mem_maximalIdeal_iff_not_mem_basicOpen U.1 y hy (sectionsRingHom b U.1 π)).2
  rw [mem_maximalIdeal, mem_nonunits_iff] at h1
  refine h1 fun hb => ?_
  have h2 : y ∈ ((idealSheafSpanSingleton π).comap b).support := by rw [← SetLike.mem_coe, support_comap_idealSheafSpanSingleton]; exact hv
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hy, idealSheafSpanSingleton_comap_ideal, Scheme.mem_zeroLocus_iff] at h2
  exact h2 _ (Ideal.mem_span_singleton_self _) hb

theorem isInvertibleAt_comap_iff (hI : IsInvertibleIdealMapIffOfFlat.{u}) {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (a : Y.IdealSheafData) (x : X) : IsInvertibleAt (a.comap g) x ↔ IsInvertibleAt a (g.base x) := by
  unfold IsInvertibleAt
  rw [stalkIdeal_comap]
  exact (hI _ _ _ (Flat.stalkMap g x) _).symm

section

variable {A C : Type u} [CommRing A] [CommRing C] {φ : A →+* C} {π : A} (H : IsFlatAdicDenseCoverOfZeroLocus φ π) {S' X : Scheme.{u}} {g : X ⟶ S'}
  {b' : X ⟶ Spec (CommRingCat.of C)} {b : S' ⟶ Spec (CommRingCat.of A)}
  (hsq : IsPullback g b' b (Spec.map (CommRingCat.ofHom φ)))

include hsq in
theorem idealSheafSpanSingleton_map_comap_eq_comap_comap (r : A) : (idealSheafSpanSingleton (φ r)).comap b' = ((idealSheafSpanSingleton r).comap b).comap g := by
  rw [← idealSheafSpanSingleton_comap_specMap, comap_comap_eq_of_comp_eq hsq.w.symm]

include hsq in
theorem comapFamily_idealSheafSpanSingleton_map {ι : Type} (h : ι → A) : comapFamily (fun j => idealSheafSpanSingleton (φ (h j))) b' = comapFamily (comapFamily (fun j => idealSheafSpanSingleton (h j)) b) g :=
  funext fun j => idealSheafSpanSingleton_map_comap_eq_comap_comap hsq (h j)

include hsq in
theorem support_comap_comap_idealSheafSpanSingleton : ((((idealSheafSpanSingleton π).comap b).comap g).support : Set X) = b'.base ⁻¹' zeroLocus (φ π) := by
  rw [support_comap, support_comap_idealSheafSpanSingleton, preimage_preimage_zeroLocus_eq hsq]

include H hsq in
theorem exists_sub_stalkMap_mem_span_pow (U : S'.affineOpens) (x : X) (hx : g.base x ∈ U.1) (hv : b.base (g.base x) ∈ zeroLocus π) (N : ℕ)
    (z : X.presheaf.stalk x) : ∃ a : S'.presheaf.stalk (g.base x),
      z - (g.stalkMap x).hom a ∈ Ideal.span {(g.stalkMap x).hom (S'.presheaf.germ U.1 _ hx (sectionsRingHom b U.1 π)) ^ N} := by
  have := isAffineHom hsq
  have hV : IsAffineOpen (g ⁻¹ᵁ U.1) := U.2.preimage g
  have hxV : x ∈ g ⁻¹ᵁ U.1 := hx
  have hgerm : ∀ r : Γ(S', U.1), X.presheaf.germ _ x hxV (g.app U.1 r) =
      (g.stalkMap x).hom (S'.presheaf.germ U.1 _ hx r) :=
    fun r => (Scheme.Hom.germ_stalkMap_apply g U.1 x hx r).symm
  rcases N with _ | N
  · refine ⟨0, ?_⟩
    rw [pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  rw [← hgerm]
  set q := X.presheaf.germ _ x hxV (g.app U.1 (sectionsRingHom b U.1 π)) with hq
  have hqm : ¬ IsUnit q := by
    rw [hq, hgerm]
    exact fun hu => not_isUnit_germ_sectionsRingHom b π U _ hx hv (isUnit_of_map_unit _ _ hu)
  have hloc := hV.isLocalization_stalk ⟨x, hxV⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : (g ⁻¹ᵁ U.1 : X.Opens))
  obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl z
  obtain ⟨r1, hr1⟩ := exists_sub_app_mem_map_span_pow H hsq U (N + 1) t
  obtain ⟨r2, hr2⟩ := exists_sub_app_mem_map_span_pow H hsq U (N + 1) s.1
  rw [Ideal.map_span, Set.image_singleton, map_pow] at hr1 hr2
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton'.1 hr1
  obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton'.1 hr2
  set G := X.presheaf.germ _ x hxV with hG
  have e3 : G t = G (g.app U.1 r1) + G c1 * q ^ (N + 1) := by
    have h := congrArg G hc1
    rw [map_mul, map_pow, map_sub] at h
    rw [hq]; linear_combination -h
  have e4 : G s.1 = G (g.app U.1 r2) + G c2 * q ^ (N + 1) := by
    have h := congrArg G hc2
    rw [map_mul, map_pow, map_sub] at h
    rw [hq]; linear_combination -h
  have hs : IsUnit (G s.1) := IsLocalization.map_units (X.presheaf.stalk x) s
  have hw : IsUnit (G (g.app U.1 r2)) := by
    by_contra hn
    have h1 : G (g.app U.1 r2) ∈ maximalIdeal _ := (mem_maximalIdeal _).2 hn
    have h2 : G c2 * q ^ (N + 1) ∈ maximalIdeal _ :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ((mem_maximalIdeal _).2 hqm) _ N.succ_pos)
    have h3 := Ideal.add_mem _ h1 h2
    rw [← e4, mem_maximalIdeal, mem_nonunits_iff] at h3
    exact h3 hs
  have hw' : IsUnit (S'.presheaf.germ U.1 _ hx r2) := by
    rw [hgerm] at hw; exact isUnit_of_map_unit _ _ hw
  refine ⟨S'.presheaf.germ U.1 _ hx r1 * ↑hw'.unit⁻¹, ?_⟩
  have e2 : (g.stalkMap x).hom (S'.presheaf.germ U.1 _ hx r1 * ↑hw'.unit⁻¹) * G (g.app U.1 r2) = G (g.app U.1 r1) := by
    rw [hG, hgerm, hgerm, ← map_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have e1 : IsLocalization.mk' (X.presheaf.stalk x) t s * G s.1 = G t := IsLocalization.mk'_spec _ t s
  have key : (IsLocalization.mk' (X.presheaf.stalk x) t s - (g.stalkMap x).hom (S'.presheaf.germ U.1 _ hx r1 * ↑hw'.unit⁻¹)) *
      (G s.1 * G (g.app U.1 r2)) = q ^ (N + 1) * (G c1 * G (g.app U.1 r2) - G (g.app U.1 r1) * G c2) := by
    linear_combination G (g.app U.1 r2) * e1 - G s.1 * e2 + G (g.app U.1 r2) * e3 - G (g.app U.1 r1) * e4
  have hu := hs.mul hw
  refine Ideal.mem_span_singleton'.2 ⟨(G c1 * G (g.app U.1 r2) - G (g.app U.1 r1) * G c2) * ↑hu.unit⁻¹, ?_⟩
  rw [mul_comm _ (q ^ (N + 1)), ← mul_assoc, ← key, mul_assoc, IsUnit.mul_val_inv, mul_one]

include H hsq in
theorem isSncAt_comap_iff [IsNoetherianRing A] [IsNoetherianRing C] (hS : IsSncIdealFamilyMapIffOfFlat.{u}) [LocallyOfFiniteType b] (x : X) (hx : b'.base x ∈ zeroLocus (φ π)) {ι : Type}
    (dd : ι → S'.IdealSheafData) :
    IsSncAt (((idealSheafSpanSingleton π).comap b).comap g) (comapFamily dd g) x ↔ IsSncAt ((idealSheafSpanSingleton π).comap b) dd (g.base x) := by
  have := H.flat
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hsq.flip inferInstance
  have : LocallyOfFiniteType b' := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq inferInstance
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian b'
  have hv : b.base (g.base x) ∈ zeroLocus π := by
    have : x ∈ g.base ⁻¹' (b.base ⁻¹' zeroLocus π) := by rw [preimage_preimage_zeroLocus_eq hsq]; exact hx
    exact this
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem (g.base x)
  unfold IsSncAt comapFamily
  simp only [stalkIdeal_comap g]
  rw [stalkIdeal_comap_idealSheafSpanSingleton b π U (g.base x) hU, Ideal.map_span, Set.image_singleton]
  refine (hS _ _ (g.stalkMap x).hom (Flat.stalkMap g x) _ ?_ (exists_sub_stalkMap_mem_span_pow H hsq U x hU hv) ι _).symm
  exact (mem_maximalIdeal _).2 (not_isUnit_germ_sectionsRingHom b π U _ hU hv)

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.LogResolutionCompletion

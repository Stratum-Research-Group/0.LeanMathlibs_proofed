import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealSheafPullback
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace StalkIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

theorem le_of_stalkIdeal_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : ∀ x, stalkIdeal A x ≤ stalkIdeal B x) : A ≤ B := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [U.2.ideal_le_iff]
  intro x hx
  rw [← StalkVanishingIdeal.stalkIdeal_eq_map_germ A x U hx, ← StalkVanishingIdeal.stalkIdeal_eq_map_germ B x U hx]
  exact h x

noncomputable def algebraMapStalk {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) (x : S) :
    k →+* S.presheaf.stalk x :=
  (M.s.stalkMap x).hom.comp (((Spec (CommRingCat.of k)).presheaf.germ ⊤ (M.s.base x) trivial).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

theorem stalkToField_algebraMapStalk {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) (x : S) (c : k) :
    stalkToField M x (algebraMapStalk M x c) = algebraMap k K c := by
  rw [← M.kcomp c]
  have h1 : algebraMapStalk M x c = (S.presheaf.germ ⊤ x (show x ∈ (⊤ : S.Opens) from trivial)).hom
      (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) := by
    simp only [algebraMapStalk, RingHom.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply M.s ⊤ x trivial _
  rw [h1]
  simp only [stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x ⊤ _ _)

theorem stalkIdeal_comap_specIdealSheaf {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (a : Ideal k) (x : S) : stalkIdeal ((Desingularization.Blowup.specIdealSheaf a).comap M.s) x = Ideal.map (algebraMapStalk M x) a := by
  rw [StalkVanishingIdeal.stalkIdeal_comap, StalkVanishingIdeal.stalkIdeal_eq_map_germ (Desingularization.Blowup.specIdealSheaf a) (M.s.base x)
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of k))⟩ trivial, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, Ideal.map_map]
  rfl

theorem algebraMapStalk_mem_stalkIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (I : S.IdealSheafData) (x : S) (c : k) (h : algebraMap k K c ∈ M.idealOfSheaf I (M.point x)) : algebraMapStalk M x c ∈ stalkIdeal I x := by
  rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point] at h
  obtain ⟨t, ht, hc⟩ := h
  rw [← stalkToField_algebraMapStalk M x c] at hc
  rw [← stalkToField_injective M x hc]
  exact ht

theorem isPrincipal_of_map_bijective {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (hf : Function.Bijective f) (I : Ideal R)
    (h : (Ideal.map f I).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨⟨b, hb⟩⟩ := h
  obtain ⟨a, rfl⟩ := hf.2 b
  refine ⟨⟨a, ?_⟩⟩
  have h2 : Ideal.map f I = Ideal.map f (Ideal.span {a}) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact hb
  have h3 := congrArg (Ideal.comap f) h2
  rw [Ideal.comap_map_of_bijective f hf, Ideal.comap_map_of_bijective f hf] at h3
  exact h3

end StalkIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.StalkIdealPullback

theorem maximalIdeal_comap_le_of_mem (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))] : MaximalIdealComapLeOfMem p := by
  intro K _ _ S _ M I h
  apply le_of_stalkIdeal_le
  intro x
  rw [stalkIdeal_comap_specIdealSheaf, p.hB.maxl, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨c, hc, rfl⟩
  apply algebraMapStalk_mem_stalkIdeal
  rcases hc with rfl | ⟨i, rfl⟩
  · rw [map_natCast]
    exact (h x).1
  · exact (h x).2 i

theorem isCompleteFFiniteBase (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : IsCompleteFFiniteBase p := by
  refine ⟨p.hB.complete, ?_⟩
  let e : ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ≃+* p.κ :=
    (Ideal.quotEquivOfEq p.hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective p.hB.red_surj)
  have hc : CharP (ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (p : ℕ) :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective (p : ℕ)
  refine ⟨hc, ?_⟩
  have hF : (frobenius p.κ (p : ℕ)).Finite := p.ffin
  have hcomp : frobenius (ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (p : ℕ) =
      (e.symm.toRingHom.comp (frobenius p.κ (p : ℕ))).comp e.toRingHom := by
    ext a
    apply e.injective
    simp [frobenius_def]
  show (frobenius (ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (p : ℕ)).Finite
  rw [hcomp]
  exact ((RingHom.Finite.of_surjective _ e.symm.surjective).comp hF).comp (RingHom.Finite.of_surjective _ e.surjective)

theorem stalkIdeal_isPrincipal_of_isEffectiveCartier : StalkIdealIsPrincipalOfIsEffectiveCartier.{u} := by
  intro X I h x
  obtain ⟨U, f, hx, -, hI⟩ := h x
  rw [StalkVanishingIdeal.stalkIdeal_eq_map_germ I x U hx, hI, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨_, rfl⟩⟩

theorem stalkIdeal_isPrincipal_of_isIso_blowup : StalkIdealIsPrincipalOfIsIsoBlowup.{u} := by
  intro X W ν J hν U hU x hx
  obtain ⟨w, hw⟩ := (ν ∣_ U).surjective ⟨x, hx⟩
  have hwx : ν.base w.1 = x := by
    have := congrArg Subtype.val hw
    rwa [morphismRestrict_base_coe] at this
  subst hwx
  have hiso : IsIso (ν.stalkMap w.1) := by
    have h1 : IsIso ((ν ∣_ U).stalkMap w) := inferInstance
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap ν U w)).1 h1
  have hbij : Function.Bijective (ν.stalkMap w.1).hom := ConcreteCategory.bijective_of_isIso _
  apply isPrincipal_of_map_bijective _ hbij
  rw [← StalkVanishingIdeal.stalkIdeal_comap]
  exact stalkIdeal_isPrincipal_of_isEffectiveCartier W _ hν.1 w.1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.TorsionQuotientInvariance
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace PrincipalIdealSheafPullback

theorem idealSheafSpanSingleton_comap_specMap {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (r : R) :
    (idealSheafSpanSingleton r).comap (Spec.map (CommRingCat.ofHom φ)) = idealSheafSpanSingleton (φ r) := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun _ : Unit => ⟨⊤, isAffineOpen_top _⟩) (by simp) fun _ => ?_
  rw [idealSheafSpanSingleton_comap_ideal, idealSheafSpanSingleton, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_span, Set.image_singleton]
  congr 2
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  rw [LocalResolutionPropertyOfCompletion.appTop_eq_appLE] at hnat
  exact (congrArg (fun f => f.hom r) hnat).symm

theorem idealSheafSpanSingleton_comap_comp_specMap {S' : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (r : R)
    (b : S' ⟶ Spec (CommRingCat.of R')) :
    (idealSheafSpanSingleton r).comap (b ≫ Spec.map (CommRingCat.ofHom φ)) = (idealSheafSpanSingleton (φ r)).comap b := by
  rw [Scheme.IdealSheafData.comap_comp, idealSheafSpanSingleton_comap_specMap]

theorem comapFamily_comp_specMap {S' : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type} (h : ι → R)
    (b : S' ⟶ Spec (CommRingCat.of R')) :
    comapFamily (fun j => idealSheafSpanSingleton (h j)) (b ≫ Spec.map (CommRingCat.ofHom φ)) = comapFamily (fun j => idealSheafSpanSingleton (φ (h j))) b := by
  funext j
  exact idealSheafSpanSingleton_comap_comp_specMap φ (h j) b

theorem idealSheafSpanSingleton_eq_of_associated {B : Type u} [CommRing B] {x y : B} (hxy : Associated x y) : idealSheafSpanSingleton x = idealSheafSpanSingleton y := by
  obtain ⟨c, rfl⟩ := hxy
  rw [idealSheafSpanSingleton, idealSheafSpanSingleton, Ideal.span_singleton_mul_right_unit c.isUnit]

end PrincipalIdealSheafPullback

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.PrincipalIdealSheafPullback in
theorem specHasLogResolutionIffQuotientTorsion : SpecHasLogResolutionIffQuotientTorsion.{u} := by
  intro R R' _ _ _ φ π N ι hc hs hk
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) := IsClosedImmersion.spec_of_surjective _ hs
  have hV : (Spec.map (CommRingCat.ofHom φ)).base ⁻¹' zeroLocus π = zeroLocus (φ π) := preimage_zeroLocus φ π
  constructor
  · intro h S' b' J' hb hJ
    have hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((idealSheafSpanSingleton (φ π)).comap b') :=
      isLocallyGeneratedByNonZeroDivisor_comap_idealSheafSpanSingleton b' _ hb.1 (by rw [support_comap, hJ])
    have hc' : (idealSheafSpanSingleton π * J'.map (Spec.map (CommRingCat.ofHom φ))).comap (Spec.map (CommRingCat.ofHom φ)) =
        idealSheafSpanSingleton (φ π) * J' := by
      rw [Scheme.IdealSheafData.comap_mul, idealSheafSpanSingleton_comap_specMap, Desingularization.Blowup.comap_map_of_isClosedImmersion]
    have hsup : ((idealSheafSpanSingleton π * J'.map (Spec.map (CommRingCat.ofHom φ))).support : Set _) = zeroLocus π := by
      rw [support_mul, support_idealSheafSpanSingleton, Set.union_eq_left, Scheme.IdealSheafData.support_map]
      refine closure_minimal ?_ (isClosed_zeroLocus π)
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ zeroLocus (φ π) := hJ ▸ hx
      exact this
    have hb2 := isBlowupAlongIdealSheaf_mul hb hE
    have hb3 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (b' ≫ Spec.map (CommRingCat.ofHom φ)) (idealSheafSpanSingleton π * J'.map (Spec.map (CommRingCat.ofHom φ))) := by
      refine ⟨by rw [Scheme.IdealSheafData.comap_comp, hc']; exact hb2.1, fun T g hg => ?_⟩
      obtain ⟨g', rfl⟩ := exists_lift_of_isLocallyGeneratedByNonZeroDivisor φ π N hs hk g hg (by rw [support_comap, hsup])
      rw [Scheme.IdealSheafData.comap_comp, hc'] at hg
      obtain ⟨k, hk1, hk2⟩ := hb2.2 T g' hg
      refine ⟨k, by beta_reduce; rw [← Category.assoc, hk1], fun k' hk' => hk2 k' ?_⟩
      beta_reduce
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom φ)), Category.assoc]; exact hk'
    have := h S' _ _ hb3 hsup
    rwa [idealSheafSpanSingleton_comap_comp_specMap, comapFamily_comp_specMap] at this
  · intro h S' b J hb hJ
    obtain ⟨b', rfl⟩ := exists_lift_of_isLocallyGeneratedByNonZeroDivisor φ π N hs hk b hb.1 (by rw [support_comap, hJ])
    have hb' : Desingularization.Blowup.IsBlowupAlongIdealSheaf b' (J.comap (Spec.map (CommRingCat.ofHom φ))) := by
      refine ⟨by rw [← Scheme.IdealSheafData.comap_comp]; exact hb.1, fun T g hg => ?_⟩
      rw [← Scheme.IdealSheafData.comap_comp] at hg
      obtain ⟨k, hk1, hk2⟩ := hb.2 T _ hg
      refine ⟨k, ?_, fun k' hk' => hk2 k' (by beta_reduce; rw [← Category.assoc, hk'])⟩
      beta_reduce
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom φ)), Category.assoc]; exact hk1
    have := h S' b' _ hb' (by rw [support_comap, hJ, hV])
    rw [idealSheafSpanSingleton_comap_comp_specMap, comapFamily_comp_specMap]
    exact this

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.PrincipalIdealSheafPullback in
theorem specHasLogResolutionOfRingEquiv : SpecHasLogResolutionOfRingEquiv.{u} := by
  intro R R' _ _ e π π' ι h h' hπ hh H S' b J hb hJ
  let E : Spec (CommRingCat.of R') ≅ Spec (CommRingCat.of R) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have hEh : E.hom = Spec.map (CommRingCat.ofHom (e : R →+* R')) := rfl
  have hE : E.hom.base ⁻¹' zeroLocus π = zeroLocus π' := (preimage_zeroLocus (e : R →+* R') π).trans (zeroLocus_eq_of_associated hπ)
  have hJ' : ((J.comap E.inv).support : Set _) = zeroLocus π := by
    rw [Scheme.IdealSheafData.support_comap]
    show E.inv.base ⁻¹' (J.support : Set _) = _
    rw [hJ, ← hE]
    ext x
    show E.hom.base (E.inv.base x) ∈ zeroLocus π ↔ _
    rw [← Scheme.Hom.comp_apply, E.inv_hom_id]; rfl
  have := H S' (b ≫ E.hom) _ (hb.comp_iso_hom E) hJ'
  rw [hEh, idealSheafSpanSingleton_comap_comp_specMap, comapFamily_comp_specMap, idealSheafSpanSingleton_eq_of_associated (x := (e : R →+* R') π) hπ] at this
  have hpb : comapFamily (fun j => idealSheafSpanSingleton ((e : R →+* R') (h j))) b = comapFamily (fun j => idealSheafSpanSingleton (h' j)) b := by
    funext j
    exact congrArg (fun I => I.comap b) (idealSheafSpanSingleton_eq_of_associated (x := (e : R →+* R') (h j)) (hh j))
  rwa [hpb] at this

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.PrincipalIdealSheafPullback in
theorem hasLogResolutionAfterBlowupOfSpec : HasLogResolutionAfterBlowupOfSpec.{u} := by
  intro B _ _ π ι h hπ H S' b J hb hJ
  refine H S' b (idealSheafSpanSingleton π * J) (isBlowupAlongIdealSheaf_mul hb (BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb (isLocallyGeneratedByNonZeroDivisor_idealSheafSpanSingleton hπ))) ?_
  rw [support_idealSheafSpanSingleton] at hJ
  rw [support_mul, support_idealSheafSpanSingleton]; exact Set.union_eq_left.2 hJ

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

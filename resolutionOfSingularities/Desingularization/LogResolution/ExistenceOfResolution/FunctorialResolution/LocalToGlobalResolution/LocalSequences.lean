import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenterPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    IsRegularLocalRing (B.presheaf.stalk (f a)) ↔ IsRegularLocalRing (A.presheaf.stalk a) := by
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (x : X) :
    IsIso (j.stalkMap x) := by
  have hs : Function.Surjective (j.stalkMap x) := j.stalkMap_surjective x
  have hf : (j.stalkMap x).hom.Flat := Flat.stalkMap j x
  let _ := (j.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (j.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_of_not_mem_center {X Y : Scheme.{u}} (β : Y ⟶ X) (c : X.IdealSheafData) (hβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong β c)
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (x : X) (hx : x ∉ c.support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have hiso := _root_.Desingularization.Blowup.blowupIsIsoOffCenter X Y β c hβ
  obtain ⟨y', hy'⟩ := (β ∣_ c.support.compl).surjective ⟨x, hx⟩
  have hg : IsOpenImmersion ((β ⁻¹ᵁ c.support.compl).ι ≫ β) := by
    rw [← morphismRestrict_ι]; infer_instance
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion ((β ⁻¹ᵁ c.support.compl).ι ≫ β) y'
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion (β ⁻¹ᵁ c.support.compl).ι y'
  have hr := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso (β ⁻¹ᵁ c.support.compl).ι y').1 (hreg _)
  have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso ((β ⁻¹ᵁ c.support.compl).ι ≫ β) y').2 hr
  have hpt : ((β ⁻¹ᵁ c.support.compl).ι ≫ β) y' = x := by
    rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hy']
    rfl
  rwa [hpt] at h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.local_resolution_of_local_sequences (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.ExistsFunctorialLocalSequences.{u}) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionAtCharZeroPoints.{u} := by
  intro j R V ξ hgen hchar
  obtain ⟨S, hSpec⟩ := hS j R
  obtain ⟨hN, hRed, hND, hTop, hCen, hCnd, hcan⟩ := hSpec V ξ hgen hchar
  haveI := hN
  set F : Set (R.localScheme V ξ) := R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)} with hF
  have hFc : IsClosed F :=
    (IsLocalRing.isClosed_singleton_closedPoint _).preimage (R.localSchemeToSpecStalk V ξ).continuous
  obtain ⟨d, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.exists_isBlowup_compositeCenter hB hRed (S V ξ) F hND hFc hCen hCnd (S V ξ).length le_rfl
  obtain ⟨hbl, hsupp⟩ := hd (S V ξ).length le_rfl
  have hqc : ∀ n < (S V ξ).length, QuasiCompact ((S V ξ).projectionToBase n) ∧
      QuasiSeparated ((S V ξ).projectionToBase n) := by
    intro n hn
    haveI := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf _ _ from (hd n hn.le).1)
    exact ⟨inferInstance, inferInstance⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter (S V ξ) d (S V ξ).length, (S V ξ).lastObj, (S V ξ).lastStructMap, hbl, hTop, hsupp,
    fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_of_not_mem_center _ _ hbl hTop x hx, ?_⟩
  intro Y y hy a b ha hb
  obtain ⟨hfa, hPa, hnea⟩ := hcan Y y hy a ha
  obtain ⟨hfb, hPb, hneb⟩ := hcan Y y hy b hb
  haveI := hfa
  haveI := hfb
  obtain ⟨hLa, hca⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_comap_of_isPullbackSeq hK (R.localSchemeMapOfEq a y ξ ha) (S Y y) (S V ξ) hPa hnea hqc d
  obtain ⟨-, hcb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_comap_of_isPullbackSeq hK (R.localSchemeMapOfEq b y ξ hb) (S Y y) (S V ξ) hPb hneb hqc d
  rw [← hLa, ← hca _ le_rfl, ← hcb _ le_rfl]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.model_resolution_of_local_sequences (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.ExistsFunctorialLocalSequences.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZeroOfBlowups.{u} := by
  intro hA hB
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.allLocallyCanonicalCharZero_of_localResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.local_resolution_of_local_sequences hS hB hK) hA

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences

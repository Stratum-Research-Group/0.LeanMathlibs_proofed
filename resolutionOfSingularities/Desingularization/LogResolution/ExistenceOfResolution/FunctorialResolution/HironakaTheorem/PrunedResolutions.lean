import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.CoproductRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtendedSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackSequenceCancellation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackSequenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibreFunctoriality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.RegularityOfLocalSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SingularLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.StalkIsomorphisms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheoremSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.RemoveIsoBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackUpToEmptyCenters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackUpToEmptyCentersSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PrunedResolutions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_prunedResolution_of_smooth (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hSm : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsCompatibleWithSmoothMorphisms Rh)
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℚ)))
    (f' : X' ⟶ Spec (CommRingCat.of (ULift.{u} ℚ))) [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    [LocallyOfFiniteType f'] [QuasiCompact f'] [IsReduced X'] (φ : X' ⟶ X) (n : ℕ)
    [SmoothOfRelativeDimension n φ] (hφ : φ ≫ f = f') :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ (Rh (ULift.{u} ℚ) X' f').withoutIsoBlowups (Rh (ULift.{u} ℚ) X f).withoutIsoBlowups :=
  (hSm (ULift.{u} ℚ) X X' f f' φ n hφ).isPullbackUpToEmptyCenters.isPullbackSequenceOfBlowups_withoutIsoBlowups

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_localSeq_resolutionSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ))
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V)) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq R Rh V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_localToAmbient R V ξ h
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq_isPullbackSeq R Rh V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_pullback_sequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient_eq R V ξ h] at hS
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_cancel coprod.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) hE.1 hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_localSeq_of_smooth (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hSm : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsCompatibleWithSmoothMorphisms Rh)
    (hE : ∀ V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V)) {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (ξ : V.X) (hg : R.IsGenericSingular V ξ)
    (hc : CharZero (V.X.residueField ξ)) (y : Y.X) (hgY : R.IsGenericSingular Y y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (ha : a.f y = ξ) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (R.localSchemeMapOfEq a y ξ ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq R Rh Y y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq R Rh V ξ) := by
  have hcY : CharZero (Y.X.residueField y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.charZero_residueField_of_map a y (ha ▸ hc)
  obtain ⟨U, n, κ, hqcU, hsm, hflκ, hκ, hsq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_smooth_open_of_relative_dimension R a y ξ ha hc hcY
  have := hqcU
  have := hsm
  have := hflκ
  have : Flat (R.localSchemeMapOfEq a y ξ ha) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.local_scheme_properties j R V ξ hg hc).2.2.2 Y y hgY a ha).1
  have hW1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_prunedResolution_of_smooth Rh hSm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R Y) (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R Y) U.ι 0 rfl
  have hW2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_prunedResolution_of_smooth Rh hSm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R Y) (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.toSpecRat_unique _ _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_of_flat_square (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hcY) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ hc) (R.localSchemeMapOfEq a y ξ ha) κ hκ hsq hW1 hW2
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_localSeq_resolutionSeq R Rh Y y hcY (hE Y)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_localSeq_resolutionSeq R Rh V ξ hc (hE V))

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.exists_compatible_local_sequences : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.ExistsCompatibleLocalSequences.{u} := by
  intro j R
  obtain ⟨Rh, hRes, hSm, -⟩ := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.strongResolutionOfSingularitiesCharZero.{u}
  have hE : ∀ V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) := fun V =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isExtensionOf_extendedResolutionSeq R Rh V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extends_along_closed_immersion coprod.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isClosed_range_inl_ambient R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq_center_ne_top R Rh V))
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq R Rh, fun V ξ hg hc => ?_⟩
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_localToAmbient R V ξ hc
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq_isPullbackSeq R Rh V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_pullback_sequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V))
  have hS' := hS
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient_eq R V ξ hc] at hS'
  exact ⟨hfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_localToAmbient R V ξ hc, hS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isLocallyNoetherian_extension_obj R V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extension_centersOver_nonRegularLocus R Rh hRes _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.singularLocus_subset_nonRegularLocus V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) (hE V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isNowhereDense_extension_center R Rh hRes _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.hironaka V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) (hE V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_mem_center_support_of_isPullbackSeq hS,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_localSeq_top R Rh hRes V ξ hc (hE V) hS',
    fun Y y hgY a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_localSeq_of_smooth R Rh hSm hE ξ hg hc y hgY a ha⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PrunedResolutions

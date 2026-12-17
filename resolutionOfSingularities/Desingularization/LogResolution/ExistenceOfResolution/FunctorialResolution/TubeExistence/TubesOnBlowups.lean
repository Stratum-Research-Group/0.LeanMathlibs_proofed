import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowupsIsoOffCentre
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsoOffCentreCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.normalizedBlowup_isIso_off_centre : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsIsoOffCentre.{u} := by
  intro V W _ K ν hν hreg
  let O : V.Opens := K.support.compl
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion O.ι ν K hν
  have hJ : K.comap O.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext x
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact x.2 hx
  rw [hJ] at hP
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := fun x => by
    have : IsRegularLocalRing (V.presheaf.stalk (O.ι.base x)) := hreg _
    have : IsRegularLocalRing ((O : Scheme.{u}).presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (asIso (O.ι.stalkMap x)).commRingCatIsoToRingEquiv
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  obtain ⟨B, b, ν', hb, hνb, hfin, -⟩ := hν
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian ν
  have : IsLocallyNoetherian (pullback ν O.ι) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ν O.ι)
  obtain ⟨θ, hθ, hθi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top hOn)
  have hsnd : IsIso (pullback.snd ν O.ι) := by
    rw [← hθ, Category.comp_id]
    exact hθi
  have e : ν ∣_ O = (pullbackRestrictIsoRestrict ν O).inv ≫ pullback.snd ν O.ι := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict, Iso.inv_hom_id_assoc]
  show IsIso (ν ∣_ O)
  rw [e]
  infer_instance

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_on_blowup (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverTower.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_on_blowup_of_isIso_off_centre p _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.normalizedBlowup_isIso_off_centre

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowups

import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureModelPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.AffineNeighborhoodChart
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel

theorem isIntegral_image {X Y : Scheme.{u}} (h : X ⟶ Y) [QuasiCompact h] [IsIntegral X] :
    IsIntegral h.image := by
  have : IrreducibleSpace h.image := by
    rw [irreducibleSpace_def]
    have h1 := (IrreducibleSpace.isIrreducible_univ X).image h.toImage.base
      h.toImage.base.hom.continuous.continuousOn
    have hd : closure (h.toImage.base '' Set.univ) = Set.univ := by
      rw [Set.image_univ]
      exact (IsDominant.denseRange (f := h.toImage)).closure_range
    have h2 := h1.closure
    rwa [hd] at h2
  have : IsSchemeTheoreticallyDominant h.toImage := ⟨Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.ker_toImage_eq_bot h⟩
  have : IsReduced h.image := IsSchemeTheoreticallyDominant.isReduced h.toImage
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem range_eq_closure_genericPoint {Y S : Scheme.{u}} [IsIntegral Y] (ι : Y ⟶ S) [IsClosedImmersion ι] :
    Set.range ι.base = closure {ι.base (genericPoint Y)} := by
  have hc : Topology.IsClosedEmbedding ι.base := ι.isClosedEmbedding
  have h := hc.isClosedMap.closure_image_eq_of_continuous hc.continuous {genericPoint Y}
  rw [Set.image_singleton, (genericPoint_spec Y).def, Set.image_univ] at h
  exact h.symm

theorem exists_isClosedImmersion_genericPoint_eq (S : Scheme.{u}) (x : S) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (ι : Y ⟶ S), IsClosedImmersion ι ∧ ι.base (genericPoint Y) = x := by
  let h := S.fromSpecResidueField x
  have hq : QuasiCompact h := by
    refine ⟨fun U _ _ => ?_⟩
    exact (Set.toFinite _).isCompact
  have hI : IsIntegral h.image := isIntegral_image h
  refine ⟨h.image, hI, h.imageι, inferInstance, ?_⟩
  let pt : Spec (S.residueField x) := IsLocalRing.closedPoint _
  have hr : Set.range h.toImage.base = {h.toImage.base pt} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [Subsingleton.elim w pt]
      rfl
    · rintro rfl
      exact ⟨pt, rfl⟩
  have hg : IsGenericPoint (h.toImage.base pt) (Set.univ : Set h.image) := by
    rw [IsGenericPoint, ← hr]
    exact (IsDominant.denseRange (f := h.toImage)).closure_range
  rw [(genericPoint_spec h.image).eq hg]
  have := Scheme.Hom.toImage_imageι h
  have h2 : (h.toImage ≫ h.imageι).base pt = h.base pt := by rw [this]
  rw [Scheme.Hom.comp_base] at h2
  exact h2.trans (S.fromSpecResidueField_apply x pt)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel

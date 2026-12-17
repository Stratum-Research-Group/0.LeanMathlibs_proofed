import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback

theorem exists_semistableBlowup_of_iso {P Q : Scheme.{u}} (O' : CommRingCat.{u}) [IsLocalRing O'] (sP : P ⟶ Spec O') (sQ : Q ⟶ Spec O')
    (e : P ≅ Q) (he : e.hom ≫ sQ = sP) :
    (∃ (a : Q.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Q), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧
      (∀ x ∈ a.support, sQ x = IsLocalRing.closedPoint O') ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ sQ)) →
    (∃ (a : P.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ P), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧
      (∀ x ∈ a.support, sP x = IsLocalRing.closedPoint O') ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ sP)) := by
  rintro ⟨a, W, π, hb, hs, hss⟩
  refine ⟨a.comap e.hom, W, π ≫ e.inv, Desingularization.Blowup.IsBlowupAlongIdealSheaf.comp_iso_hom (π := π) (I := a) hb e.symm, ?_, ?_⟩
  · intro x hx
    have hx' : e.hom.base x ∈ a.support := by
      rw [Scheme.IdealSheafData.support_comap] at hx
      exact hx
    rw [← he, Scheme.Hom.comp_base, TopCat.comp_app]
    exact hs _ hx'
  · have h1 : e.inv ≫ sP = sQ := by rw [← he, Iso.inv_hom_id_assoc]
    rw [Category.assoc, h1]
    exact hss

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback

theorem hasSemistableModelCompIffPullback : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback.{u} := by
  intro X S S' f q O' _ γ
  let e := pullbackLeftPullbackSndIso f q γ
  have he : e.hom ≫ pullback.snd f (γ ≫ q) = pullback.snd (pullback.snd f q) γ :=
    pullbackLeftPullbackSndIso_hom_snd f q γ
  constructor
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback.exists_semistableBlowup_of_iso O' _ _ e he
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback.exists_semistableBlowup_of_iso O' _ _ e.symm (by rw [Iso.symm_hom, Iso.inv_comp_eq, he])

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

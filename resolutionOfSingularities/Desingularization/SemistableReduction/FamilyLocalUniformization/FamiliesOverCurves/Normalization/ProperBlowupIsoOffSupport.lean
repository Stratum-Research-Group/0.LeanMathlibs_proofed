import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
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
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem existsProperBlowupIsoOffSupport : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsProperBlowupIsoOffSupport.{u} := by
  intro Y _ a
  obtain ⟨W, π, hB⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf Y a
  refine ⟨W, π, hB, Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hB, fun U hU => ?_⟩
  have h1 := hB.restrict U
  have htop : a.comap U.ι = ⊤ :=
    Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ (fun x hx => hU _ hx x.2)
  rw [htop] at h1
  exact h1.isIso_of_top

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

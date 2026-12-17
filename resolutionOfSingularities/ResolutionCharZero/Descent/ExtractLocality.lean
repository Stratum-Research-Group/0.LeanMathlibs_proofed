import Mathlib
import ResolutionCharZero.Blowup.Prune
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SNCEmpty
import ResolutionCharZero.Descent.AffineRule
import ResolutionCharZero.Descent.EmbeddedAlgorithm
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Resolution.ChartExtract
import ResolutionCharZero.Resolution.Extract
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def EmptyListIsSNCOnSmooth : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSNCPosition q []

theorem emptyListIsSNCOnSmooth : EmptyListIsSNCOnSmooth.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact isSNCPosition_nil q

theorem hasProperCenters_embeddedRuleOfPrinc (A : PrincAlg.{u}) (h : ChartExtractionWorks A) :
    (embeddedRuleOfPrinc A h).HasProperCenters := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.toChartSetup A).rawSeq (h k Y p D)).prune.length := hi
  exact BlowupSeq.prune_center_ne_top _ hi'

theorem toAffineRule_embeddedRuleOfPrinc (A : PrincAlg.{u}) (h : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : EmptyFamilyIsSNCPosition.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hw : ExtractionWorks A hemb hsnc hsm) :
    (embeddedRuleOfPrinc A h).toAffineRule (affineSpaceSelection hemb hsnc hsm) =
      extractedAffineRule A hemb hsnc hsm hw := by
  funext k _ _ Y p _ _ _ _
  rw [EmbeddedRule.toAffineRule_apply, affineSpaceSelection_apply]
  exact embeddedRuleOfPrinc_affineSpaceChart A h hemb hsnc hsm hw k Y p

end Hironaka

end

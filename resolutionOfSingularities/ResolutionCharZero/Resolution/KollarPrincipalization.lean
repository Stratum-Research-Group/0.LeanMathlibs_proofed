import Mathlib
import Foliation.Compat.Blowups.BlowupProper
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Charts.BlowupSubscheme
import ResolutionCharZero.Coordinates.AffineSpaceCoordinates
import ResolutionCharZero.Descent.ChartLocality
import ResolutionCharZero.Descent.EmbeddedAlgorithm
import ResolutionCharZero.Descent.GluingExistence
import ResolutionCharZero.Descent.SmoothChartBaseChange
import ResolutionCharZero.Isolation.ChartInputs
import ResolutionCharZero.Isolation.ChartIsolationStep
import ResolutionCharZero.Isolation.Step
import ResolutionCharZero.Isolation.VanishingConcrete
import ResolutionCharZero.Isolation.VanishingInput
import ResolutionCharZero.Principalization.ClosedEmbedding.ClosedEmbeddingCodim
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedCorrect
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.KollarRulesCorrect
import ResolutionCharZero.Principalization.PrincAssembly
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.RadicalCenter
import ResolutionCharZero.Resolution.AffineCase
import ResolutionCharZero.Resolution.AffineEmbedding
import ResolutionCharZero.Resolution.AffineSpaceInputs
import ResolutionCharZero.Resolution.ChartBlowup
import ResolutionCharZero.Resolution.ChartExtract
import ResolutionCharZero.Resolution.Extract
import ResolutionCharZero.Resolution.ExtractBlowup
import ResolutionCharZero.Resolution.StrongResolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem kollarRules_correct :
    (kollarRules blowupRestrictsToClosedSubscheme.{u}).Correct :=
  correct_kollarRules blowupRestrictsToClosedSubscheme

noncomputable abbrev kollarPrincipalization : PrincAlg.{u} :=
  kollarPrincipalizationOf blowupRestrictsToClosedSubscheme radicalCenterProp.{u}

theorem extractionIsolates_of_chartIsolation (A : PrincAlg.{u}) (h : ChartIsolation.{u} A) :
    ExtractionIsolates.{u} A affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth := by
  intro k _ _ Y pY _ _ _ _ i hi
  exact h k Y pY
    (affineSpaceChart affineEmbedsInAffineSpace emptyFamilyIsSNCPosition
      affineSpaceIsSmooth k Y pY) i hi

theorem chartIsolationInputs_kollarPrincipalization :
    Isolation.ChartIsolationInputs Isolation.vanishingRule.{u} kollarPrincipalization.{u} := by
  have h : Isolation.reducedVanishing.{u} = Isolation.vanishingRule.{u} := by
    funext X T
    rw [Isolation.vanishingRule_apply]
    rfl
  have h2 := Isolation.chartIsolationInputs_reducedVanishing kollarPrincipalization.{u}
  rwa [h] at h2

theorem chartIsolation_kollarPrincipalization :
    ChartIsolation.{u} kollarPrincipalization.{u} :=
  Isolation.chartIsolation_kollarPrincipalizationOf Isolation.vanishingGeomInput.{u}
    blowupRestrictsToClosedSubscheme.{u} kollarRules_correct radicalCenterProp.{u}
    chartIsolationInputs_kollarPrincipalization.{u}

theorem chartExtractionWorks_kollarPrincipalization :
    ChartExtractionWorks kollarPrincipalization.{u} :=
  chartExtractionWorks_of_chartIsolation kollarPrincipalization.{u}
    chartIsolation_kollarPrincipalization

theorem extractionWorks_kollarPrincipalization :
    ExtractionWorks kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth :=
  extractionWorks_of_extractionIsolates kollarPrincipalization.{u} affineEmbedsInAffineSpace
    emptyFamilyIsSNCPosition affineSpaceIsSmooth
    (extractionIsolates_of_chartIsolation kollarPrincipalization.{u}
      chartIsolation_kollarPrincipalization)
    (extractAmbientNoetherian kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    blowupRestrictsToClosedSubscheme

theorem isPrincAlg_kollarPrincipalization : IsPrincAlg kollarPrincipalization.{u} :=
  isPrincAlg_kollarPrincipalizationOf blowupRestrictsToClosedSubscheme kollarRules_correct
    radicalCenterProp
    (closedEmbeddingCompat (kollarRules blowupRestrictsToClosedSubscheme) kollarRules_correct)

noncomputable def kollarAffineRule : AffineRule.{u} :=
  extractedAffineRule kollarPrincipalization.{u} affineEmbedsInAffineSpace
    emptyFamilyIsSNCPosition affineSpaceIsSmooth extractionWorks_kollarPrincipalization

end Hironaka

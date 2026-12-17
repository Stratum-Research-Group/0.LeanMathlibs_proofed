import Mathlib
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.ClopenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.NoetherianBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.DimensionRecursion
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.DivisorReduction.DivisorReductionSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedOrderReduction.OrderReductionAlgorithm
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.PrincipalizationConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FunctorialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.AmbientEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IsoInvariance
universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution

theorem blowupPreservesNoetherian : BlowupPreservesNoetherian.{u} := by
  repeat intro _
  rename_i h
  exact isNoetherian_of_isBlowupAlongIdealSheaf h

def canonicalAlgorithmRules (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) : PrincipalizationRules.{u} where
  divisorRed := fun T alg j =>
    DivisorReduction.divisorReductionSeq hres blowupPreservesNoetherian T alg j
  maxOrderRed := fun T rc => orderReductionSeq comapIsoInvariance T rc
  orderRed := fun T rc => MaxContactReduction.reduceOrder comapIsoInvariance T rc

def canonicalPrincipalization (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hrad : SmoothSubschemeIdealIsRadical.{u}) : PrincipalizationAlgorithm.{u} :=
  (canonicalAlgorithmRules hres).principalization hrad

theorem isFunctorialPrincipalization_canonicalPrincipalization (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hB : (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension) (hrad : SmoothSubschemeIdealIsRadical.{u})
    (hemb : CommutesWithClosedImmersion.{u} (canonicalAlgorithmRules hres)) :
    IsFunctorialPrincipalization (canonicalPrincipalization hres hrad) :=
  PrincipalizationRules.isFunctorialPrincipalization_principalization (canonicalAlgorithmRules hres) hB hrad hemb

end Desingularization.LogResolution.CharZeroEmbeddedResolution

end

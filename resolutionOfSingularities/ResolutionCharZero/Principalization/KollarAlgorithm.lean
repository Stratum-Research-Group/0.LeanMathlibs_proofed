import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStep
import ResolutionCharZero.Principalization.MarkedOrderReduction.OrderReduction
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBody
import ResolutionCharZero.Principalization.PrincAssembly
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.AmbientTower
import ResolutionCharZero.Principalization.Seq.IsoInvariant

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem blowupOfNoetherianIsNoetherian : BlowupOfNoetherianIsNoetherian.{u} := by
  repeat intro _
  rename_i h
  exact isNoetherian_of_isBlowup h

def kollarRules (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) : AlgorithmRules.{u} where
  divisorRed := fun T alg j =>
    DivisorRedStep.step hres blowupOfNoetherianIsNoetherian T alg j
  maxOrderRed := fun T rc => orderRedAlg isoInvariance T rc
  orderRed := fun T rc => MaxContactBody.body isoInvariance T rc

def kollarPrincipalizationOf (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hrad : RadicalCenterProp.{u}) : PrincAlg.{u} :=
  (kollarRules hres).principalization hrad

theorem isPrincAlg_kollarPrincipalizationOf (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hB : (kollarRules hres).Correct) (hrad : RadicalCenterProp.{u})
    (hemb : ClosedEmbeddingCompat.{u} (kollarRules hres)) :
    IsPrincAlg (kollarPrincipalizationOf hres hrad) :=
  AlgorithmRules.isPrincAlg_principalization (kollarRules hres) hB hrad hemb

end Hironaka

end

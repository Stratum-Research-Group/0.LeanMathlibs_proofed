import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedAssembly
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedCorrect
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.MarkedOrderReduction.GeomInputs
import ResolutionCharZero.Principalization.MarkedOrderReduction.MarkedOrderEndResults
import ResolutionCharZero.Principalization.MarkedOrderReduction.MaxOrderRedCorrect
import ResolutionCharZero.Principalization.OrderReduction.OrderRedBodyAssembly
import ResolutionCharZero.Principalization.Seq.IsoInvariant
import ResolutionCharZero.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem correct_kollarRules_of_inputs
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hdiv : DivisorRedStep.DivisorRedInputs hres)
    (hG : GeomInputs.{u}) :
    (kollarRules hres).Correct where
  divisorSpec := isDivisorRedSpec_divisorFamily_kollarRules hres hdiv
  divisorShift := isDivisorShiftSpec_divisorFamily_kollarRules hres hdiv
  maxOrderSpec := fun n A L hspec =>
    MaxOrderRed.isMaxOrderRedSpec_kollarRules hG hres n A L hspec
  orderSpec := OrderRedBody.isOrderRedSpec_kollar_of_inputs hres

theorem correct_kollarRules
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    (kollarRules hres).Correct :=
  correct_kollarRules_of_inputs hres
    (divisorRedInputs_kollarRules hres)
    geomInputs_complete.{u}

end Hironaka

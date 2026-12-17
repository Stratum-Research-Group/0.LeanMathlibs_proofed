import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.MarkedOrderReduction.GeomInputs
import ResolutionCharZero.Principalization.MarkedOrderReduction.MonomialResidualCore
import ResolutionCharZero.Principalization.MarkedOrderReduction.MonomialStrictTransformResidual
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualGeomInputs
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualOrderBound
import ResolutionCharZero.Principalization.Monomial.MonomialBoundaryComponents
import ResolutionCharZero.Principalization.Monomial.MonomialTransformedComponents
import ResolutionCharZero.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem BlowupMonomialResidual.inputs_unconditional : BlowupMonomialResidual.Inputs.{u} where
  transformed_components := transformed_components_of_isBlowup
  strictTransform_components := components_strictTransform_boundary

theorem geomInputs_complete : GeomInputs.{u} :=
  geomInputs_of_residual
    (OrderRedResidualInputs.of_strictTransform
      (StrictTransformResidualCore.strictTransformResidualInputs
        (BlowupMonomialResidual.strictTransformResidualCoreInputs
          BlowupMonomialResidual.inputs_unconditional)))

theorem isMaxOrderRedSpec_kollarRules_of_orderRed
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  BlowupMonomialResidual.isMaxOrderRedSpec_kollarRules
    BlowupMonomialResidual.inputs_unconditional hres n A B hspec

end Hironaka

end

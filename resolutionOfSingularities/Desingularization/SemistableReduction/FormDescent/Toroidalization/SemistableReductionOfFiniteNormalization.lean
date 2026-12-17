import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.CompatibleModels
import Desingularization.SemistableReduction.FormDescent.Toroidalization.NormalizedComponentModels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableComponents
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem semistableReductionOfBlowup_of_normalizationIsFinite (hB1 : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u}) (hS : ExistsNormalizedComponentModels.{u}) (hB : DiscreteFormAlgebraHypotheses.{u}) (hN : NormalizationIsFinite.{u}) (hC : ExistsIdealSheafOfCoherentIdeal.{u}) (hO : ExistsIdealBlowupEqNormalizedBlowup.{u})
    (hSt : IsStrictSemistableOfRegularSemistableStalks.{u}) (hF : BaseFunctionEqOfCompatible.{u}) : SemistableReductionOfBlowupOverFracField.{u} :=
  _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.semistableReductionOfBlowup_of_semistableBlowupOfIntegral hB1 hS hB (existsSemistableBlowupOfIntegral_of_normalizationIsFinite hN hC hO hSt hF)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

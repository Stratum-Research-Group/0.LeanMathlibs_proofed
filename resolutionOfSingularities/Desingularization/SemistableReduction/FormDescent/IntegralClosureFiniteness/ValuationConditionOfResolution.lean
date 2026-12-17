import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.ValuationConditionOfIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Mathlib
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem valuationConditionOfResolution_of_integralClosureFinite (h0 : GaussRingFiniteness.FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u}) (h1 : GaussRingFiniteness.ValuationRingEssFiniteTypeOfEtaleCharts.{u}) (h2 : GaussRingFiniteness.GaussRingIntegralClosureFiniteOfEssFiniteType.{u}) (h3 : GaussRingFiniteness.PolynomialRingIntegralClosureFiniteOfGaussRing.{u})
    (h4 : GaussRingFiniteness.IntegralClosureFiniteTypeOfPolynomialRing.{u}) (h5 : IntegralClosureFiniteOverAlgClosedFields.{u}) : ValuationConditionOfResolution.{u} :=
  fun hR p _ kk _ _ _ g => (integralClosureFiniteType_iff_normalizationIsFG g.vE).1 (GaussRingFiniteness.integralClosureFiniteType_of_isAlgClosedNontrivialCountableValued h0 h1 h2 h3 h4 g.Eb g.vE g.ground (h5 g.Eb)
    (fun L _ _ v hv => hR p g.Eb g.vE g.ground (g.valuation_natCast_lt_one_of_charP p) L v hv))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

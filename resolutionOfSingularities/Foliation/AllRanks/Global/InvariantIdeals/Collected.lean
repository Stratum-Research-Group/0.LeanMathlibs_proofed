import Foliation.AllRanks.Global.InvariantIdeals.CollectedFromFibreProducts
import Foliation.AllRanks.Global.InvariantIdeals.EtaleNeighbourhoodFibreProduct

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem invariant_isIntegralClosureStable_everyCover : InvariantIdealStableOnEveryCover.{u} := invariantIdealStableOnEveryCover_of_fibreProducts etaleNeighborhood_fibreProduct_exists' admissibleCoverCompositum goodCoverAutomorphismTransport integralClosure_stable_of_etale_jointlySurjective isIntegralClosureStable_finerCover_iff

theorem invariant_add_mul : InvariantIdealSumMul.{u} := invariantIdealSumMul_of_invariantIdealStableOnEveryCover invariant_isIntegralClosureStable_everyCover

theorem nblInvariant_preGood_global : NormalizedBlowupPreGood.{u} := nbl_isPreGood_of_integralClosure_stable invariant_isIntegralClosureStable_everyCover

theorem nblInvariant_goodCover_chart : NormalizedBlowupChartGoodCover.{u} := nbl_isGoodAdmissibleCover_of_integralClosure_stable invariant_isIntegralClosureStable_everyCover

theorem nblInvariant_preGood : NormalizedBlowupOfInvariantPreGood.{u} := normalizedBlowupOfInvariantPreGood_of_preGood_of_chartGoodCover nblInvariant_preGood_global nblInvariant_goodCover_chart

theorem invariantIdeals_all :
    (LatticeFreeDirectSummand.{u} ∧ LatticeFiniteExtension.{u} ∧ MemValuationLogDerivationsIff.{u} ∧ LatticeDualInLogForms.{u} ∧ LatticeInSpanIffDualInLogForms.{u} ∧ FreeSubmoduleEqLogDerivations.{u} ∧ FinerCoverGood.{u} ∧
    StableIdealBlowupLogDerivations.{u} ∧ ReesValuativeCriterion.{u} ∧ IntegralClosureStableIffRees.{u} ∧ IntegralClosureStableOfPowerEq.{u} ∧ IntegralClosureStableIffFinerCover.{u} ∧ EtaleBaseChangeGoodCover.{u} ∧
    EtaleBaseChangeGoodCoverStable.{u} ∧ IntegralClosureStableDescent.{u} ∧ LogDerivationsEtaleBaseChange.{u} ∧ InvertibleIdealInvariant.{u} ∧ PreGoodOpenSubset.{u} ∧ PreGoodUnion.{u} ∧
    GoodCoverOfEtale.{u} ∧ AdmissibleCoverCompositum.{u}) ∧
    EtaleNeighbourhoodFibreProducts.{u} ∧ GoodCoverAutomorphismTransport.{u} ∧ InvariantIdealStableOnEveryCover.{u} ∧ InvariantIdealSumMul.{u} ∧ NormalizedBlowupPreGood.{u} ∧ NormalizedBlowupChartGoodCover.{u} ∧
    NormalizedBlowupOfInvariantPreGood.{u} :=
  ⟨invariantIdeals_unconditional, etaleNeighborhood_fibreProduct_exists', goodCoverAutomorphismTransport, invariant_isIntegralClosureStable_everyCover, invariant_add_mul, nblInvariant_preGood_global,
    nblInvariant_goodCover_chart, nblInvariant_preGood⟩

end Foliation.AllRanks.Global.InvariantIdeals

import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion
import Foliation.AllRanks.Global.InvariantIdeals.PreGoodUnionAndDualLattice
import Foliation.AllRanks.Global.InvariantIdeals.DualBasisCriterion
import Foliation.AllRanks.Global.InvariantIdeals.FreeLatticeDirectSummand
import Foliation.AllRanks.Global.InvariantIdeals.LatticeUnderFiniteExtension
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.AllRanks.Global.InvariantIdeals.FinerAdmissibleCovers
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuativeCriterionProof
import Foliation.AllRanks.Global.InvariantIdeals.InvertibleIdealsInvariant
import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationFreeness
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverClosure
import Foliation.AllRanks.Global.InvariantIdeals.PreGoodOpenSubsets
import Foliation.AllRanks.Global.InvariantIdeals.FreeSubmoduleEquality
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodProof
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverComposita
import Foliation.AllRanks.Global.InvariantIdeals.NormalizedBlowupPreGoodSplit
import Foliation.AllRanks.Global.InvariantIdeals.BlowupChartGoodCover
import Foliation.AllRanks.Global.InvariantIdeals.IntegralClosureStableDescent

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem isIntegralClosureStable_finerCover_iff : IntegralClosureStableIffFinerCover.{u} := isIntegralClosureStable_finerCover_iff_of_finerCovers finerCoverGood

theorem goodCover_normalization_of_etale : GoodCoverOfEtale.{u} := goodCover_normalization_of_etale_of_etaleStable etaleBaseChangeGoodCoverStable

theorem invariantIdeals_unconditional :
    LatticeFreeDirectSummand.{u} ∧ LatticeFiniteExtension.{u} ∧ MemValuationLogDerivationsIff.{u} ∧ LatticeDualInLogForms.{u} ∧ LatticeInSpanIffDualInLogForms.{u} ∧ FreeSubmoduleEqLogDerivations.{u} ∧ FinerCoverGood.{u} ∧
    StableIdealBlowupLogDerivations.{u} ∧ ReesValuativeCriterion.{u} ∧ IntegralClosureStableIffRees.{u} ∧ IntegralClosureStableOfPowerEq.{u} ∧ IntegralClosureStableIffFinerCover.{u} ∧ EtaleBaseChangeGoodCover.{u} ∧
    EtaleBaseChangeGoodCoverStable.{u} ∧ IntegralClosureStableDescent.{u} ∧ LogDerivationsEtaleBaseChange.{u} ∧ InvertibleIdealInvariant.{u} ∧ PreGoodOpenSubset.{u} ∧ PreGoodUnion.{u} ∧
    GoodCoverOfEtale.{u} ∧ AdmissibleCoverCompositum.{u} :=
  ⟨lmu_free_directSummand, lmu_finiteExtension, mem_valuationLogDerivations_iff_dlog, lmuDualDescription, dualBasisCriterion, freeSubmoduleEqLogDerivations, finerCoverGood,
    stableIdeal_blowup_logarithmic, reesValuativeCriterion_holds, integralClosureStableIffRees, integralClosureStableOfPowerEq, isIntegralClosureStable_finerCover_iff, etaleBaseChangeGoodCover,
    etaleBaseChangeGoodCoverStable, integralClosure_stable_of_etale_jointlySurjective, logDerivationsEtaleBaseChange, invertible_invariant, preGoodOpenSubset, preGood_iUnion,
    goodCover_normalization_of_etale, admissibleCoverCompositum'⟩

theorem nblInvariant_preGood_of_global_of_everyCover (hG : NormalizedBlowupPreGood.{u}) (h6e : InvariantIdealStableOnEveryCover.{u}) : NormalizedBlowupOfInvariantPreGood.{u} :=
  normalizedBlowupOfInvariantPreGood_of_preGood_of_chartGoodCover hG (nbl_isGoodAdmissibleCover_of_integralClosure_stable h6e)

theorem invariantIdeals_remaining_of_everyCover_of_global (h6e : InvariantIdealStableOnEveryCover.{u}) (hG : NormalizedBlowupPreGood.{u}) :
    InvariantIdealStableOnEveryCover.{u} ∧ InvariantIdealSumMul.{u} ∧ NormalizedBlowupOfInvariantPreGood.{u} :=
  ⟨h6e, invariantIdealSumMul_of_invariantIdealStableOnEveryCover h6e, nblInvariant_preGood_of_global_of_everyCover hG h6e⟩

end Foliation.AllRanks.Global.InvariantIdeals

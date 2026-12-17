import Mathlib
import Foliation.EquivariantResolution.MaxContactFinalCall

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem coverTripleLiftsAlongCoverSeq_of_liftsAlongMarkedSeqOfDifferenceInDerivIdealIter (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) (hT : LiftsAlongStrictPullbackSeqIff.{u}) (hCL : OpensCoprodDescIsLocalIso.{u})
    (hFA : ExistsFiniteAffineSNCChartCover.{u}) (hHyp : AdmissibleHypersurfaceLeDerivIdealIter.{u}) (hCC : ExistsChartCorrectedDerivation.{u})
    (hSG : SigmaDerivationsGlue.{u}) (hSP : SigmaPreservesOfSummands.{u}) (hSIN : SigmaLocallyInIdealDerOfSummands.{u}) (hCl : LiftsAlongMarkedSeqOfDifferenceInDerivIdealIter.{u})
    (hMI : IsMarkedAlongSeqOfBlowupDataIsMarked.{u}) (hMP : IsMarkedAlongSeqStrictPullbackOfLocalIso.{u}) : CoverTripleLiftsAlongCoverSeq.{u} := by
  intro hres n hD T h θS hSI hSB
  have hVS := MaxContactStepTwo.valid_coverTriple OrderRedBody.starFacts _ T h
  have hO := MaxContactStepTwo.orderAt_coverTriple_ideal_le OrderRedBody.starFacts _ T h
  have hH := MaxContactStepTwo.isAdmissibleHypersurface_coverContact OrderRedBody.starFacts _ T h
  have hHsnc := MaxContactStepTwo.isSNCPosition_coverContact OrderRedBody.starFacts _ T h
  obtain ⟨θs, h0, hs⟩ := liftsAlongBlowupData_stepTwoLoop hM hres n hD T (MaxContactStep.coverTriple T h.valid) h.dim_prop hVS hO
    θS hSI hSB _ le_rfl
  exact liftsAlongBlowupData_callStep T (MaxContactStep.coverTriple T h.valid) _ _ _ _ 0 θS θs h0 hs
    (fun hft hdim hmk => liftsAlongBlowupData_finalCall hM hT hCL hFA hHyp hCC hSG hSP hSIN hCl hMI hMP hres n hD T
      (MaxContactStep.coverTriple T h.valid) h.dim_prop hVS hO _ hH hHsnc θS hSI hSB _ θs h0 hs hft hdim hmk)

theorem orderReductionLiftsOfDivisorReduction_of_liftsAlongMarkedSeqOfDifferenceInDerivIdealIter (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) (hT : LiftsAlongStrictPullbackSeqIff.{u}) (hCL : OpensCoprodDescIsLocalIso.{u})
    (hFA : ExistsFiniteAffineSNCChartCover.{u}) (hHyp : AdmissibleHypersurfaceLeDerivIdealIter.{u}) (hCC : ExistsChartCorrectedDerivation.{u})
    (hSG : SigmaDerivationsGlue.{u}) (hSP : SigmaPreservesOfSummands.{u}) (hSIN : SigmaLocallyInIdealDerOfSummands.{u}) (hCl : LiftsAlongMarkedSeqOfDifferenceInDerivIdealIter.{u})
    (hMI : IsMarkedAlongSeqOfBlowupDataIsMarked.{u}) (hMP : IsMarkedAlongSeqStrictPullbackOfLocalIso.{u}) : OrderReductionLiftsOfDivisorReduction.{u} :=
  orderReductionLiftsOfDivisorReduction_of_coverTripleLiftsAlongCoverSeq (coverTripleLiftsAlongCoverSeq_of_liftsAlongMarkedSeqOfDifferenceInDerivIdealIter hM hT hCL hFA hHyp hCC hSG hSP hSIN hCl hMI hMP) hT hCL

end Foliation.EquivariantResolution

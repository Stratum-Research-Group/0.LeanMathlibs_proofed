import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrecompleteLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Mathlib.RingTheory.Smooth.AdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer NNReal
universe u

theorem exists_pow_eq_sum_mul_of_le_radicalIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hVa : VarietyProperties k)
    (hI : IdealSheafProperties k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {S : Finset K} (hSD : ∀ f ∈ S, f ∈ A)
    (hS0 : ∃ f ∈ S, f ≠ 0) {g : K} (hg : g ∈ A)
    (hcos : ∀ R ∈ spec A, spanIn R {g} ⊆ radicalIn R (spanIn R (S : Set K))) :
    ∃ m : ℕ, ∃ c : S → K, g ^ m = ∑ f : S, c f * f ∧ ∀ f, c f ∈ A := by
  obtain ⟨M, hM⟩ := SncTransferOfCoherentCharts.exists_pow_mem_spanIn_of_le_radicalIn hVa hI hA (T := (S : Set K)) (fun f hf => hSD f hf) hS0 hg hcos
  obtain ⟨c, hc⟩ := (Submodule.mem_span_finset' (s := S)).1 hM
  exact ⟨M, fun f => (c f : K), hc.symm.trans (Finset.sum_congr rfl fun _ _ => rfl), fun f => (c f).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts

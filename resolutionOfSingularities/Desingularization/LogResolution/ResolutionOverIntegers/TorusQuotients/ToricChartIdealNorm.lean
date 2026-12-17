import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPower
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Mathlib.RingTheory.Smooth.AdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PolynomialApproximationOfTiltValues
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ElementarySymmetricValuation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem mem_tube_of_subset_of_mem {A B : PointSpace k K'} (hAB : A ⊆ B) {w : LocalSeminorm k K'} (hw : w ∈ boundaryTube X'.F A) : w ∈ boundaryTube X'.F B := by
  obtain ⟨⟨h1, h2, R, hR, hc⟩, h3⟩ := hw
  exact ⟨⟨h1, h2, R, hAB hR, hc⟩, h3⟩

theorem idealNorm_eq_sup_of_spanIn_range (hPt : ValuativePointProperties k) {A : Subalgebra k K'} (hAX : spec A ⊆ X'.F.X) {J : IdealSheaf k K'} {r : ℕ} (hr : 0 < r)
    {g : Fin r → K'} (hgA : ∀ i, g i ∈ A) (hJg : ∀ R' ∈ spec A, J R' = spanIn R' (Set.range g))
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {w : LocalSeminorm k K'} {R : Subalgebra k K'} (hRA : R ∈ spec A) (hc : w.IsCentredAt R) :
    idealNorm X'.F.X J w = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i => w.v (g i)) := by
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨⟨g0, ⟨i0, rfl⟩, he⟩, hle⟩ := hPt.norm (W := X'.F.X) (J := J) X'.F.var (hAX hRA) hc (Set.finite_range g)
    (Set.range_nonempty_iff_nonempty.2 ⟨⟨0, hr⟩⟩) (by rintro _ ⟨i, rfl⟩; exact hAR (hgA i)) (hJg R hRA)
  apply le_antisymm
  · rw [he]; exact Finset.le_sup' (fun i => w.v (g i)) (Finset.mem_univ i0)
  · refine Finset.sup'_le _ _ fun i _ => hle _ ?_
    rw [hJg R hRA]; exact Submodule.subset_span ⟨i, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm

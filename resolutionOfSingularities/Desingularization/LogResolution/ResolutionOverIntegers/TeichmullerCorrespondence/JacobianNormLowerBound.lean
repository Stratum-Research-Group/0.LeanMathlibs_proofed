import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart IsLocalRing
universe u

def SpanEqOfSupNormEq (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (R : Subalgebra k K),
    IsNormalVariety X → R ∈ X → (T : Finset K) → (g : K) → (∀ f ∈ T, f ∈ R) → g ∈ R → g ≠ 0 →
    (∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → (⨆ f ∈ T, w.v f) = w.v g) →
    spanIn R (T : Set K) = spanIn R {g} ∧ ∃ f ∈ T, ∃ u ∈ R, IsUnitIn R u ∧ f = u * g

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

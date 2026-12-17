import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

def NormalizedBlowupValuativeCriterion (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O' : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K),
    IsNormalVariety O' → IsCoherentIdeal O' J → (∃ R ∈ O', w.IsCentredAt R) → 0 < idealNorm O' J w → ∃ R' ∈ normalizedBlowup O' J, w.IsCentredAt R'

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

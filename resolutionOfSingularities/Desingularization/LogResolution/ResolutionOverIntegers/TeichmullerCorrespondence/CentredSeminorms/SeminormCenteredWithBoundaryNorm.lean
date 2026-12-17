import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

def ExistsSeminormCentredWithBoundaryNorm (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (W : PointSpace k K)
    (R : Subalgebra k K),
    IsNormalVariety W → R ∈ W → (∃ R₀ ∈ F.X, Dominates R R₀) → (1 : K) ∉ pullback F.X F.π R →
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt R ∧ 0 < idealNorm F.X F.π w ∧ idealNorm F.X F.π w < 1

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

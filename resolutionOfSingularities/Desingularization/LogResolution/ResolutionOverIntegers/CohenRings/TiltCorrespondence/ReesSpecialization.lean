import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesSpecializationCriterion (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (Ach : Subalgebra k K)
    (T : Finset K) (J : IdealSheaf k K) (w w' : LocalSeminorm k K) (R R' : Subalgebra k K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → spec Ach ⊆ F.X → (∀ f ∈ T, f ∈ Ach) → (∃ f ∈ T, f ≠ 0) →
    (∀ R₀ ∈ spec Ach, J R₀ = spanIn R₀ T) → IsCosupportedIn (spec Ach) J (pullback F.X F.π) →
    w ∈ F.tube (spec Ach) → w' ∈ F.tube (spec Ach) →
    R ∈ normalizedBlowup (spec Ach) J → w.IsCentredAt R → R' ∈ normalizedBlowup (spec Ach) J → w'.IsCentredAt R' →
    (R' ≤ R ↔ ∀ (d : ℕ) (h : K), h ∈ Ach → h ∈ idealIntegralClosure Ach ((Submodule.span Ach (T : Set K) ^ d : Submodule Ach K) : Set K) →
      w.v h < idealNorm (spec Ach) J w ^ d → w'.v h < idealNorm (spec Ach) J w' ^ d)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

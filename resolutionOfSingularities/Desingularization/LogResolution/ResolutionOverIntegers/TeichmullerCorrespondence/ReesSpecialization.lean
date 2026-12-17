import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def ReesSpecializationCriterion (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (Ach : Subalgebra k K)
    (T : Finset K) (J : IdealSheaf k K) (w w' : LocalSeminorm k K) (R R' : Subalgebra k K),
    IsNormalAffineChart Ach → spec Ach ⊆ F.X → (∀ f ∈ T, f ∈ Ach) → (∃ f ∈ T, f ≠ 0) →
    (∀ R₀ ∈ spec Ach, J R₀ = spanIn R₀ T) → IsCosupportedIn (spec Ach) J (pullback F.X F.π) →
    w ∈ F.tube (spec Ach) → w' ∈ F.tube (spec Ach) →
    R ∈ normalizedBlowup (spec Ach) J → w.IsCentredAt R → R' ∈ normalizedBlowup (spec Ach) J → w'.IsCentredAt R' →
    (R' ≤ R ↔ ∀ (d : ℕ) (h : K), h ∈ Ach → h ∈ idealIntegralClosure Ach ((Submodule.span Ach (T : Set K) ^ d : Submodule Ach K) : Set K) →
      w.v h < idealNorm (spec Ach) J w ^ d → w'.v h < idealNorm (spec Ach) J w' ^ d)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

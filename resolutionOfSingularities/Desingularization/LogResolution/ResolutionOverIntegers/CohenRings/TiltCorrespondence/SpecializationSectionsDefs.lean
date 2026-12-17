import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.QuasiProjectiveSectionsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveClosedSubspace
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SpecializationHasQuasiProjectiveSections : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (η' : Subalgebra k K)
    (K' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] (ρ' : η' →ₐ[k] K') (F' : EquivariantBoundaryVariety k K' j),
    Nonempty (QuasiProjectiveSections F) → η' ∈ F.X →
    (∃ Ach, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ F.G.IsHomogeneous Ach ∧ η' ∈ spec Ach ∧ spec Ach ⊆ F.X ∧
      ∀ a ∈ Ach, a ∈ nonUnitsIn η' → ∃ (L : Finset (Fin j → ℤ)) (al : (Fin j → ℤ) → K),
        (∀ l ∈ L, al l ∈ Ach ∧ al l ∈ F.G.pc l ∧ al l ∈ nonUnitsIn η') ∧ a = ∑ l ∈ L, al l) →
    Function.Surjective ρ' →
    (∀ x : η', ρ' x = 0 ↔ ¬ IsUnitIn η' (x : K)) →
    F'.X ⊆ {R' | ∃ R ∈ F.X, R ≤ η' ∧ R' = specializationImage η' ρ' R} →
    (∀ l, (F'.G.pc l : Set K') = ρ' '' {x : η' | (x : K) ∈ F.G.pc l}) →
    Nonempty (QuasiProjectiveSections F')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

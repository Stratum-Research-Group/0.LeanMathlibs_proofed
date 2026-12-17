import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.PrimeSpanSingletonIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R0 : Subalgebra k K} (h : R0 ∈ X) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R0 ∈ spec A ∧ spec A ⊆ X := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  rw [hXe] at h ⊢
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 h
  exact ⟨A, hch A hAs, hRA, Set.subset_biUnion_of_mem hAs⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((chartAxioms_of_isNoetherianRing k).spec_iff.1 h).2.1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations

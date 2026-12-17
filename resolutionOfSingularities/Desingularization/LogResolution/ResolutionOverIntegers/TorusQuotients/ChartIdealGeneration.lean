import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.UntiltIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem le_localizationAt {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (q : Ideal A) :
    A ≤ localizationAt A q := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ spec A) :
    A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact le_localizationAt A q

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall

import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.PrincipalLocusCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullPullbackDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryMonoidSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_pow_eq_spanIn_pow_of_eq_spanIn_singleton {R : Subalgebra k K} {J : Set K} {g : K} (h : J = spanIn R {g}) (n : ℕ) :
    (((Submodule.span R J) ^ n : Submodule R K) : Set K) = spanIn R {g ^ n} := by
  rw [h]
  show ((Submodule.span R (Submodule.span R {g} : Set K) ^ n : Submodule R K) : Set K) = _
  rw [Submodule.span_span, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem isOpenSubspace_trans {A B C : PointSpace k K} (h₁ : IsOpenSubspace A B) (h₂ : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h₁.1.trans h₂.1, h₁.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts

import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StableModelDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogRegularPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.NormalVarietyBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularSpecialFiberFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_fin_zero (X : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) (fun i : Fin 0 => i.elim0) R = pullback X π R := by
  apply Set.Subset.antisymm
  · show spanIn R _ ⊆ spanIn R _
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨a, ha, b, ⟨hbR, -⟩, rfl⟩
    have h : a * b = (⟨b, hbR⟩ : R) • a := by simp [Subalgebra.smul_def, mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ ha
  · intro x hx
    refine subset_spanIn ⟨x, hx, 1, ⟨R.one_mem, fun O hO => ?_⟩, (mul_one x).symm⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hO
    exact i.elim0

theorem isSncAt_boundaryIdealWithDivisors_fin_zero_iff (X : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) :
    IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) (fun i : Fin 0 => i.elim0)) R ↔ IsSncAt (pullback X π) R := by
  unfold IsSncAt
  rw [boundaryIdealWithDivisors_fin_zero]

theorem isMonomialAt_fin_zero_iff (X : PointSpace k K) (π J : IdealSheaf k K) (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback X π) (fun i : Fin 0 => i.elim0) J R ↔ IsMonomialIdealAt (pullback X π) J R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt boundaryMonoid
  rw [boundaryIdealWithDivisors_fin_zero]

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension

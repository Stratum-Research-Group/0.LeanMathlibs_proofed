import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.CubeLogBlowup.MonomialExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitIdeal_eq_spanIn_one (R : Subalgebra k K) : unitIdeal R = spanIn R ({1} : Set K) := by
  apply subset_antisymm
  · intro x hx
    exact mem_spanIn_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩
  · exact spanIn_subset_of_subset (by rintro _ rfl; exact R.one_mem)

theorem isMonomialIdealAt_unitIdeal {π : IdealSheaf k K} {R : Subalgebra k K} (hπR : π R ⊆ R) : IsMonomialIdealAt π unitIdeal R := by
  apply subset_antisymm
  · intro x hx
    have h : x * 1 ∈ spanIn R (unitIdeal R ∩ boundaryMonoid π R) :=
      mul_mem_spanIn hx (subset_spanIn R (unitIdeal R ∩ boundaryMonoid π R) ⟨R.one_mem, one_mem_boundaryMonoid hπR⟩)
    rwa [mul_one] at h
  · exact spanIn_subset_of_subset Set.inter_subset_left

theorem spanIn_subset_extendByClosure {W : PointSpace k K} {m : IdealSheaf k K} {R : Subalgebra k K}
    (hm : ∀ R' ∈ W, ∃ X : Set K, m R' = spanIn R' X) {S : Set K} (hS : S ⊆ extendByClosure W m R) :
    spanIn R S ⊆ extendByClosure W m R := by
  intro x hx
  refine ⟨spanIn_subset_of_subset (fun y hy => (hS hy).1) hx, fun R' hR' hle => ?_⟩
  obtain ⟨X, hX⟩ := hm R' hR'
  have h1 : spanIn R S ⊆ spanIn R' (m R') :=
    (spanIn_subset_of_le hle S).trans (spanIn_mono fun y hy => (hS hy).2 R' hR' hle)
  rw [spanIn_idem hX] at h1
  exact h1 hx

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.CubeLogBlowup.MonomialExtension

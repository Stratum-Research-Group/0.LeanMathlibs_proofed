import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.DominationUnderRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem map_mem_spanIn_image (ι : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (h : ∀ x ∈ R, ι x ∈ R') (S : Set K) :
    ∀ y ∈ spanIn R S, ι y ∈ spanIn R' (ι '' S) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem (Submodule.span R' (ι '' S))
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    have e : ι (r • x) = (⟨ι r, h _ r.2⟩ : R') • ι x := by
      show ι ((r : K) * x) = ι r * ι x
      rw [map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hx

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction

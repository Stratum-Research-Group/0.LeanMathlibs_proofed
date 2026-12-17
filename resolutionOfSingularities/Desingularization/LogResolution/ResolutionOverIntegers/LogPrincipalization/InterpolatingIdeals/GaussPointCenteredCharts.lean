import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace GaussPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    x ∈ spanIn R' S := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : K), h a.2⟩ : R') • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

end

end GaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace WeightIdealNormBound

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem mem_of_mem_spanIn {R : Subalgebra k K'} {S : Set K'} (h : S ⊆ R) {x : K'} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem apply_le_of_mem_ideal_span {S₁ : Type*} [CommRing S₁] (ν : S₁ → ℝ) (h01 : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1)
    (hmul : ∀ x y, ν (x * y) = ν x * ν y) (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (h0 : ν 0 = 0)
    {T : Set S₁} {M : ℝ} (hM : 0 ≤ M) (hT : ∀ y ∈ T, ν y ≤ M) {x : S₁} (hx : x ∈ Ideal.span T) : ν x ≤ M := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => rw [h0]; exact hM
  | add x y _ _ hx hy => exact (hadd x y).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, hmul]; exact (mul_le_of_le_one_left (h01 x).1 (h01 r).2).trans hx

theorem isUnitIn_inv {R : Subalgebra k K'} {s : K'} (hs : IsUnitIn R s) : IsUnitIn R s⁻¹ :=
  ⟨hs.2.2, inv_ne_zero hs.2.1, by rw [inv_inv]; exact hs.1⟩

theorem mem_of_mem_spec {A R' : Subalgebra k K'} (h : R' ∈ spec A) {x : K'} (hx : x ∈ A) : x ∈ R' := by
  obtain ⟨q, -, rfl⟩ := h
  exact Algebra.subset_adjoin (Or.inl hx)

end

end WeightIdealNormBound

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

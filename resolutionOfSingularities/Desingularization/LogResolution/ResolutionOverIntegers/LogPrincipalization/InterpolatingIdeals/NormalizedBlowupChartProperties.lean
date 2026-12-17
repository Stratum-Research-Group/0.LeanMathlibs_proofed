import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace GaussPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem div_mem_of_mem_spanIn {Rt R : Subalgebra k K} (hle : Rt ≤ R) {G : Set K} {j : K}
    (hG : ∀ g ∈ G, g / j ∈ R) {f : K} (hf : f ∈ spanIn Rt G) : f / j ∈ R := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact R.mul_mem (hle a.2) hx

theorem isNormal_of_mem_normalizedBlowup (hB : ChartAxioms k) [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup W J) : IsNormal R := by
  obtain ⟨_, _, _, _, _, A, rfl, hRA, _⟩ := h
  exact NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hRA

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : ChartAxioms k) [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup W J) : IsLocalSubalgebra R := by
  obtain ⟨_, _, _, _, _, A, rfl, hRA, _⟩ := h
  exact (hB.spec_iff.1 hRA).1

end
end GaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

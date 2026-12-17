import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowupMembership
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalize_adjoin_comap_units_le (hb : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {R1 : Subalgebra k K} {rR1 : Set K} {h : K}
    {R R' Q : Subalgebra k K'} {P : Set K'} {j u : K'}
    (hRq : R'.comap i ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))))
    (hR1R : R1.map i ≤ R) (hRQ : R ≤ Q) (hQ : IsNormal Q) (hdom : Desingularization.LogRegularModels.Dominates R' Q) (hj0 : j ≠ 0)
    (hP : ∀ x ∈ P, x / j ∈ Q) (hr : ∀ f ∈ rR1, i (f / h) * j ∈ P) (hu : u * j ∈ P) (huU : Desingularization.LogRegularModels.IsUnitIn R' u) :
    Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {u, u⁻¹})) ≤ Q := by
  have hPQ : ∀ y, y * j ∈ P → y ∈ Q := fun y hy => by
    have := hP _ hy
    rwa [mul_div_assoc, div_self hj0, mul_one] at this
  have huQ : u ∈ Q := hPQ u hu
  have hDQ : (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))).map i ≤ Q := by
    refine map_normalize_le hb i ?_ hQ
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx | ⟨f, hf, rfl⟩, rfl⟩
    · exact hRQ (hR1R (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · exact hPQ _ (hr f hf)
  refine normalize_le_of_isNormal hb (Algebra.adjoin_le ?_) hQ
  rintro x (⟨y, hy, rfl⟩ | rfl | rfl)
  · obtain ⟨a, ha, b, hbD, hbu, rfl⟩ := ((hb.spec_iff).1 hRq).2.2 y hy
    have haQ : i a ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
    have hbQ : i b ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨b, hbD, rfl⟩)
    have hbU : Desingularization.LogRegularModels.IsUnitIn Q (i b) := isUnit_of_dominates_of_mem hdom hbQ ((isUnit_comap_iff i R' b).1 hbu)
    rw [map_div₀, div_eq_mul_inv]
    exact Q.mul_mem haQ hbU.2.2
  · exact huQ
  · exact (isUnit_of_dominates_of_mem hdom huQ huU).2.2

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination

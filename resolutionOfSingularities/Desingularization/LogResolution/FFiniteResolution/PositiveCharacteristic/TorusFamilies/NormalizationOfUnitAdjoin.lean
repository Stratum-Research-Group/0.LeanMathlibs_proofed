import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupMembership
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_adjoin_unit_le (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {R1 : Subalgebra k K} {rR1 : Set K} {h : K}
    {R R' Q : Subalgebra k K'} {P : Set K'} {j u : K'}
    (hRq : R'.comap i ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))))
    (hR1R : R1.map i ≤ R) (hRQ : R ≤ Q) (hQ : IsNormal Q) (hdom : Dominates R' Q) (hj0 : j ≠ 0)
    (hP : ∀ x ∈ P, x / j ∈ Q) (hr : ∀ f ∈ rR1, i (f / h) * j ∈ P) (hu : u * j ∈ P) (huU : IsUnitIn R' u) :
    GlobalPresentations.normalization (Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {u, u⁻¹})) ≤ Q := by
  have hPQ : ∀ y, y * j ∈ P → y ∈ Q := fun y hy => by
    have hmem := hP _ hy
    rwa [mul_div_assoc, div_self hj0, mul_one] at hmem
  have huQ : u ∈ Q := hPQ u hu
  have hDQ : (GlobalPresentations.normalization (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / h) '' rR1))).map i ≤ Q := by
    refine map_normalization_le hb i ?_ hQ
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx | ⟨f, hf, rfl⟩, rfl⟩
    · exact hRQ (hR1R (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · exact hPQ _ (hr f hf)
  refine normalization_le_of_isNormal hb (Algebra.adjoin_le ?_) hQ
  rintro x (⟨y, hy, rfl⟩ | rfl | rfl)
  · obtain ⟨a, ha, b, hbD, hbu, rfl⟩ := ((hb.spec_iff).1 hRq).2.2 y hy
    have haQ : i a ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
    have hbQ : i b ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨b, hbD, rfl⟩)
    have hbU : IsUnitIn Q (i b) := isUnitIn_of_dominates_of_mem hdom hbQ ((isUnitIn_comap_iff i R' b).1 hbu)
    rw [map_div₀, div_eq_mul_inv]
    exact Q.mul_mem haQ hbU.2.2
  · exact huQ
  · exact (isUnitIn_of_dominates_of_mem hdom huQ huU).2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups

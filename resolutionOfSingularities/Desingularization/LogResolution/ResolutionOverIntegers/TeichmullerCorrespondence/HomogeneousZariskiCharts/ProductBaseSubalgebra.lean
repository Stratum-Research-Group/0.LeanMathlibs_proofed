import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchedLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ L : Type u} [CommRing Λ] [Field L] [Algebra Λ L]

theorem exists_inv_mem_adjoinInverse_mul {B : Subalgebra Λ L} {u y : L} (hu : u ∈ B) (hu0 : u ≠ 0) (hy : y ∈ adjoinInverse B u) (hy0 : y ≠ 0) :
    ∃ y' ∈ B, y' ≠ 0 ∧ adjoinInverse B u ≤ adjoinInverse B (u * y') ∧ y⁻¹ ∈ adjoinInverse B (u * y') ∧ ∃ n : ℕ, y' = u ^ n * y := by
  obtain ⟨n, hn⟩ := HomogeneousOutside.exists_pow_mul_mem_of_mem_adjoinInverse hu hu0 hy
  have hy'0 : u ^ n * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hy0
  have huy : u * (u ^ n * y) ≠ 0 := mul_ne_zero hu0 hy'0
  refine ⟨u ^ n * y, hn, hy'0, HomogeneousOutside.adjoinInverse_le_adjoinInverse_mul_of_mem_right hn huy, ?_, n, rfl⟩
  have h1 : (u ^ n * y)⁻¹ ∈ adjoinInverse B (u * (u ^ n * y)) :=
    inv_mem_adjoinInverse_of_mul_eq hu (by rw [mul_comm]) huy
  have h2 : y⁻¹ = u ^ n * (u ^ n * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul]
  rw [h2]
  exact mul_mem (pow_mem (HomogeneousOutside.le_adjoinInverse B _ hu) _) h1

theorem inv_mem_adjoinInverse_mul_prod {B : Subalgebra Λ L} {u : L} {ι' : Type*} (s : Finset ι') (g : ι' → L) (hu : u ∈ B)
    (hu0 : u ≠ 0) (hg : ∀ i ∈ s, g i ∈ B) (hg0 : ∀ i ∈ s, g i ≠ 0) :
    u * ∏ i ∈ s, g i ≠ 0 ∧ u * ∏ i ∈ s, g i ∈ B ∧ adjoinInverse B u ≤ adjoinInverse B (u * ∏ i ∈ s, g i) ∧
      ∀ i ∈ s, (g i)⁻¹ ∈ adjoinInverse B (u * ∏ i ∈ s, g i) := by
  classical
  have hp0 : ∏ i ∈ s, g i ≠ 0 := Finset.prod_ne_zero_iff.2 hg0
  have hpB : ∏ i ∈ s, g i ∈ B := prod_mem hg
  have hne : u * ∏ i ∈ s, g i ≠ 0 := mul_ne_zero hu0 hp0
  refine ⟨hne, mul_mem hu hpB, HomogeneousOutside.adjoinInverse_le_adjoinInverse_mul_of_mem_right hpB hne, fun i hi => ?_⟩
  refine inv_mem_adjoinInverse_of_mul_eq (y := u * ∏ j ∈ s.erase i, g j)
    (mul_mem hu (prod_mem fun j hj => hg j (Finset.mem_of_mem_erase hj))) ?_ hne
  rw [mul_left_comm, Finset.mul_prod_erase s g hi]

theorem inv_mul_mem {C : Subalgebra Λ L} {x y : L} (hx : x⁻¹ ∈ C) (hy : y⁻¹ ∈ C) : (x * y)⁻¹ ∈ C := by
  rw [mul_inv]; exact mul_mem hx hy

theorem inv_pow_mul_mem {C : Subalgebra Λ L} {x y : L} (n : ℕ) (hx : x⁻¹ ∈ C) (hy : y⁻¹ ∈ C) :
    (x ^ n * y)⁻¹ ∈ C := by
  rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem hx _) hy

theorem inv_prod_mem {C : Subalgebra Λ L} {ι' : Type*} (s : Finset ι') (g : ι' → L) (hg : ∀ i ∈ s, (g i)⁻¹ ∈ C) :
    (∏ i ∈ s, g i)⁻¹ ∈ C := by
  rw [← Finset.prod_inv_distrib]; exact prod_mem hg

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra

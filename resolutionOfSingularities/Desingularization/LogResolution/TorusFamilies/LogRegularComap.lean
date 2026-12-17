import Desingularization.LogResolution.TorusFamilies.LogRegularTorificChart
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_mem_of_inv_mem {S : Subalgebra k K'} {u : K'} (hu : u ∈ S) (hu' : u⁻¹ ∈ S) (n : ℤ) : u ^ n ∈ S := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact S.pow_mem hu n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hu' _

theorem mem_radical_comap_of_map_mem_radical (i : K →ₐ[k] K') {R : Subalgebra k K'} {x y : K} (hy : y ≠ 0) (h : i x ∈ Desingularization.LogRegularModels.radical R {i y}) :
    x ∈ Desingularization.LogRegularModels.radical (R.comap i) {y} := by
  rw [mem_radical_singleton] at h ⊢
  obtain ⟨hx, n, r, hr, e⟩ := h
  have hiy : i y ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hy
  refine ⟨hx, n, x ^ n / y, ?_, by rw [div_mul_cancel₀ _ hy]⟩
  show i (x ^ n / y) ∈ R
  rw [map_div₀, map_pow, e, mul_div_cancel_right₀ _ hiy]; exact hr

theorem apply_zero_zero_eq_mul_apply_zero_zero_one {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (z : ℤ) : wt ((0, 0, z) : ExponentLattice r c) = z * wt (0, 0, 1) := by
  have : ((0, 0, z) : ExponentLattice r c) = z • ((0, 0, 1) : ExponentLattice r c) := by ext <;> simp
  rw [this, map_zsmul, smul_eq_mul]

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

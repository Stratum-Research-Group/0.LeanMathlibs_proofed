import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DualFrameJacobian
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_mul_pow_le_sum_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, ∀ j ≤ N, f i = f j → i = j) (c : ℕ → Ω) (hc : ∀ j, c j ∈ K)
    {i : ℕ} (hi : i ≤ N) : w (c i) * w a ^ f i ≤ w (∑ j ∈ Finset.range (N + 1), c j * a ^ f j) := by
  classical
  set G : Polynomial Ω := ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * X ^ f j with hGdef
  have hcoef : ∀ m, G.coeff m = ∑ j ∈ Finset.range (N + 1), if m = f j then c j else 0 := by
    intro m; simp [G, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hK : ∀ m, G.coeff m ∈ K := fun m => by
    rw [hcoef]; exact sum_mem fun j _ => by split_ifs; exacts [hc j, zero_mem _]
  have hfi : G.coeff (f i) = c i := by
    rw [hcoef, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [if_neg]
      intro h
      exact hji (hf j (by simp at hj; omega) i hi h.symm)
    · intro h; simp at h; omega
  have hev : G.eval a = ∑ j ∈ Finset.range (N + 1), c j * a ^ f j := by
    simp [G, Polynomial.eval_finsetSum]
  have := hG.2 G hK (f i)
  rwa [hfi, hev] at this

theorem valuation_coeff_le_eval_pow_mul_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (a ^ n * h) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (a ^ n * h)) := by
  rcases le_or_gt i H.natDegree with hi | hi
  · have e : H.eval (a ^ n * h) = ∑ j ∈ Finset.range (H.natDegree + 1), (H.coeff j * h ^ j) * a ^ (n * j) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul]; ring
    have := valuation_mul_pow_le_sum_of_isGaussVariable hG H.natDegree (fun j => n * j)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hn hij) (fun j => H.coeff j * h ^ j)
      (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    calc w (H.coeff i) = w (H.coeff i) * (w (a ^ n * h)) ^ i := by rw [hz, one_pow, mul_one]
      _ = w (H.coeff i * h ^ i) * w a ^ (n * i) := by
          simp only [map_mul, map_pow, mul_pow, pow_mul]; ring
      _ ≤ _ := this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem valuation_coeff_le_eval_div_pow_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) {n : ℕ} (hn : 0 < n) {h : Ω}
    (hh : h ∈ K) (hz : w (h / a ^ n) = 1) (H : Polynomial Ω) (hH : ∀ i, H.coeff i ∈ K) (i : ℕ) :
    w (H.coeff i) ≤ w (H.eval (h / a ^ n)) := by
  have ha : a ≠ 0 := hG.1
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  have hwh : w h = w a ^ n := by
    rw [map_div₀, map_pow] at hz
    exact (div_eq_one_iff_eq (pow_pos hwa n).ne').1 hz
  rcases le_or_gt i H.natDegree with hi | hi
  · set N := H.natDegree
    have e : a ^ (n * N) * H.eval (h / a ^ n) =
        ∑ j ∈ Finset.range (N + 1), (H.coeff j * h ^ j) * a ^ (n * (N - j)) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := by simp at hj; omega
      have : a ^ (n * N) = a ^ (n * (N - j)) * (a ^ n) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1
        rw [← Nat.mul_add]; congr 1; omega
      rw [this, div_pow]
      field_simp
    have := valuation_mul_pow_le_sum_of_isGaussVariable hG N (fun j => n * (N - j))
      (fun i hi j hj hij => by
        have := Nat.eq_of_mul_eq_mul_left hn hij
        omega) (fun j => H.coeff j * h ^ j) (fun j => mul_mem (hH j) (pow_mem hh j)) hi
    rw [← e] at this
    have hpos : 0 < w a ^ (n * N) := pow_pos hwa _
    refine le_of_mul_le_mul_left ?_ hpos
    calc w a ^ (n * N) * w (H.coeff i) = w (H.coeff i * h ^ i) * w a ^ (n * (N - i)) := by
          rw [map_mul, map_pow, hwh, ← pow_mul, mul_assoc, ← pow_add, mul_comm]
          congr 2
          rw [← Nat.mul_add]; congr 1; omega
      _ ≤ _ := this
      _ = _ := by rw [map_mul, map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le

theorem laurentMonomial_mem {ι : Type} [Fintype ι] {u : ι → Ω} (F : IntermediateField k Ω) (hu : ∀ i, u i ∈ F)
    (a : ι → ℤ) : laurentMonomial u a ∈ F :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem valuation_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem memIdealSpan_laurentMonomial_mul {R : Subalgebra k Ω} {r c : ℕ} {x : Fin r → Ω} (y : Fin c → Ω) (hx : ∀ j, x j ∈ R)
    (hx0 : ∀ j, x j ≠ 0) {e : Ω} (he : e ∈ R) (α : Fin r → ℤ) (hα : ∀ j, 0 < α j) (j0 : Fin r) :
    MemIdealSpan R (Sum.elim x y) (laurentMonomial x α * e) := by
  classical
  have h1 : α = (α - Pi.single j0 1) + Pi.single j0 1 := by simp
  rw [h1, laurentMonomial_add hx0, laurentMonomial_single, mul_comm (laurentMonomial x _), mul_assoc, mul_comm]
  refine MemIdealSpan.mul_left (mul_mem ?_ he) (MemIdealSpan.apply (z := Sum.elim x y) (Sum.inl j0))
  refine Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx fun j => ?_
  have := hα j
  rcases eq_or_ne j j0 with rfl | hj
  · simp; omega
  · simp [hj]; omega

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

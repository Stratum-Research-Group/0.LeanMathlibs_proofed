import Mathlib
import Foliation.Curves.GaloisCharts.WeightedMonomialIdeal

namespace Foliation.Curves.GaloisCharts

universe u

section Stab

variable {O : Type*} [CommRing O] {n : ℕ} {x : Fin n → O} {w : Fin n → ℕ} {θ : O → O}

theorem leibnizMap_zero_of_additive (hadd : ∀ a b, θ (a + b) = θ a + θ b) : θ 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  linear_combination -h

theorem leibnizMap_one_eq_zero (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) : θ 1 = 0 := by
  have h := hmul 1 1
  simp only [one_mul] at h
  linear_combination -h

theorem leibnizMap_mul_mem_weightedIdeal (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) {a b : ℕ} {f g : O}
    (hf : f ∈ weightedIdeal x w a) (hθf : θ f ∈ weightedIdeal x w (a + 1)) (hg : g ∈ weightedIdeal x w b) (hθg : θ g ∈ weightedIdeal x w (b + 1)) :
    θ (f * g) ∈ weightedIdeal x w (a + b + 1) := by
  rw [hmul]
  refine add_mem ?_ ?_
  · exact weightedIdeal_antitone x w (by omega) (mul_mem_weightedIdeal_add x w hf hθg)
  · exact weightedIdeal_antitone x w (by omega) (mul_mem_weightedIdeal_add x w hg hθf)

theorem leibnizMap_paramMonomial_mem_weightedIdeal (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hx : ∀ i, θ (x i) ∈ weightedIdeal x w (w i + 1)) (α : Fin n →₀ ℕ) :
    θ (paramMonomial x α) ∈ weightedIdeal x w (Finsupp.weight w α + 1) := by
  induction α using Finsupp.induction with
  | zero =>
    have : paramMonomial x (0 : Fin n →₀ ℕ) = 1 := Finsupp.prod_zero_index
    rw [this, leibnizMap_one_eq_zero hmul]; exact zero_mem _
  | single_add i e β _ _ ih =>
    have hwt : ∀ k : ℕ, Finsupp.weight w (Finsupp.single i k) = k * w i := by
      intro k; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    have hmem : ∀ k : ℕ, x i ^ k ∈ weightedIdeal x w (k * w i) := by
      intro k
      have := paramMonomial_mem_weightedIdeal x w (a := k * w i) (α := Finsupp.single i k) (le_of_eq (hwt k).symm)
      rwa [paramMonomial_single] at this
    have hpow : ∀ k : ℕ, θ (x i ^ k) ∈ weightedIdeal x w (k * w i + 1) := by
      intro k
      induction k with
      | zero => rw [pow_zero, leibnizMap_one_eq_zero hmul]; exact zero_mem _
      | succ k ihk =>
        rw [pow_succ]
        have := leibnizMap_mul_mem_weightedIdeal hmul (hmem k) ihk (param_mem_weightedIdeal_weight x w i) (hx i)
        rwa [show k * w i + w i = (k + 1) * w i by ring] at this
    rw [paramMonomial_add, paramMonomial_single, map_add, hwt]
    exact leibnizMap_mul_mem_weightedIdeal hmul (hmem e) (hpow e) (paramMonomial_mem_weightedIdeal x w le_rfl) ih

end Stab

theorem leibnizMapRaisesWeightedOrder : LeibnizMapRaisesWeightedOrder.{u} := by
  intro O _ n x w θ hadd hmul h1 hx a f hf
  unfold weightedIdeal at hf
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨α, hα, rfl⟩ := hz
    exact weightedIdeal_antitone x w (by omega) (leibnizMap_paramMonomial_mem_weightedIdeal hmul hx α)
  | zero => rw [leibnizMap_zero_of_additive hadd]; exact zero_mem _
  | add y z _ _ hy hz => rw [hadd]; exact add_mem hy hz
  | smul c z hz ih =>
    rw [smul_eq_mul, hmul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (mul_mem_weightedIdeal_add x w hz (h1 c))

end Foliation.Curves.GaloisCharts

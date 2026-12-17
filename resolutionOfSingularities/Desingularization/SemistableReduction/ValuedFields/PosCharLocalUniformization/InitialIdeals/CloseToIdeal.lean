import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
open Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin

section
variable {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem initialIdealCenter.of_mem_ideal (h : initialIdeal R z f) : initialIdealCenter R z f := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨0, 0, a, by simp, zero_mem _, ha, by simp⟩

theorem initialIdealCenter.zero : initialIdealCenter R z 0 := initialIdealCenter.of_mem_ideal Desingularization.SemistableReduction.RegularModels.LocalUniformization.initialIdeal.zero

theorem initialIdealCenter.generator (i : ι) : initialIdealCenter R z (z i) := initialIdealCenter.of_mem_ideal (initialIdeal.of_mem_generators i)

theorem initialIdealCenter.const {ϖ : k} (hϖ : w (algebraMap k Ω ϖ) < 1) : initialIdealCenter R z (algebraMap k Ω ϖ) :=
  ⟨ϖ, 1, 0, hϖ, one_mem _, fun _ => zero_mem _, by simp⟩

theorem initialIdealCenter.mul_left (hg : g ∈ R) (hf : initialIdealCenter R z f) : initialIdealCenter R z (g * f) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine ⟨ϖ, g * a₀, fun i => g * a i, hϖ, mul_mem hg ha₀, fun i => mul_mem hg (ha i), ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem initialIdealCenter.add_of_le {ϖ ϖ' : k} {a₀ b₀ : Ω} (_hϖ : w (algebraMap k Ω ϖ) < 1) (ha₀ : a₀ ∈ R) (hb₀ : b₀ ∈ R)
    (h : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ)) :
    ∃ c ∈ R, algebraMap k Ω ϖ * a₀ + algebraMap k Ω ϖ' * b₀ = algebraMap k Ω ϖ * c := by
  by_cases h0 : ϖ = 0
  · have h0' : algebraMap k Ω ϖ' = 0 := by
      rw [h0, map_zero, map_zero] at h
      exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    exact ⟨0, zero_mem _, by simp [h0, h0']⟩
  · have hn : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨a₀ + algebraMap k Ω (ϖ' / ϖ) * b₀, add_mem ha₀ (mul_mem (algebraMap_mem_of_le R ?_) hb₀), ?_⟩
    · rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ h (by positivity)
    · have e : algebraMap k Ω ϖ * (algebraMap k Ω ϖ' / algebraMap k Ω ϖ) = algebraMap k Ω ϖ' := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn, mul_one]
      rw [map_div₀, mul_add, ← mul_assoc, e]

theorem initialIdealCenter.add (hf : initialIdealCenter R z f) (hg : initialIdealCenter R z g) : initialIdealCenter R z (f + g) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  obtain ⟨ϖ', b₀, b, hϖ', hb₀, hb, rfl⟩ := hg
  rcases le_total (w (algebraMap k Ω ϖ')) (w (algebraMap k Ω ϖ)) with h | h
  · obtain ⟨c, hc, e⟩ := initialIdealCenter.add_of_le hϖ ha₀ hb₀ h
    refine ⟨ϖ, c, a + b, hϖ, hc, fun i => add_mem (ha i) (hb i), ?_⟩
    rw [← e]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · obtain ⟨c, hc, e⟩ := initialIdealCenter.add_of_le hϖ' hb₀ ha₀ h
    refine ⟨ϖ', c, a + b, hϖ', hc, fun i => add_mem (ha i) (hb i), ?_⟩
    rw [← e]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem initialIdealCenter.sub (hf : initialIdealCenter R z f) (hg : initialIdealCenter R z g) : initialIdealCenter R z (f - g) := by
  have := hf.add (initialIdealCenter.mul_left (neg_mem (one_mem R)) hg)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

theorem initialIdealCenter.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, initialIdealCenter R z (F a)) :
    initialIdealCenter R z (∑ a ∈ s, F a) :=
  Finset.sum_induction F (initialIdealCenter R z) (fun _ _ => initialIdealCenter.add) initialIdealCenter.zero h

theorem initialIdealCenter.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (h : R ≤ R') (hz : ∀ i, initialIdealCenter R' z' (z i))
    (hf : initialIdealCenter R z f) : initialIdealCenter R' z' f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  rw [mul_comm (algebraMap k Ω ϖ)]
  exact (initialIdealCenter.mul_left (h ha₀) (initialIdealCenter.const hϖ)).add
    (initialIdealCenter.sum _ fun i _ => initialIdealCenter.mul_left (h (ha i)) (hz i))

theorem initialIdealCenter.mem (hz : ∀ i, z i ∈ R) (hf : initialIdealCenter R z f) : f ∈ R := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact add_mem (mul_mem (algebraMap_mem_of_le R hϖ.le) ha₀) (sum_mem fun i _ => mul_mem (ha i) (hz i))

theorem initialIdealCenter.lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : initialIdealCenter R z f) : w f < 1 := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (initialIdeal.valuation_lt_one hR hz ⟨a, ha, rfl⟩))
  rw [map_mul]
  calc w (algebraMap k Ω ϖ) * w a₀ ≤ w (algebraMap k Ω ϖ) * 1 :=
        mul_le_mul_of_nonneg_left (hR _ ha₀) (by positivity)
    _ < 1 := by rwa [mul_one]

end

end Desingularization.SemistableReduction.RegularModels.LocalUniformization

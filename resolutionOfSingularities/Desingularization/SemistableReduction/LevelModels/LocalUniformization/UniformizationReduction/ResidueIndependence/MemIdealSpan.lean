import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra

section
variable {R R' : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (h : MemIdealSpan R z f) : MemIdealSpanSupMaximalIdealOfBase R z f := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨0, 0, a, by simp, zero_mem _, ha, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.zero : MemIdealSpanSupMaximalIdealOfBase R z 0 := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.zero

theorem MemIdealSpanSupMaximalIdealOfBase.generator (i : ι) : MemIdealSpanSupMaximalIdealOfBase R z (z i) := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.generator i)

theorem MemIdealSpanSupMaximalIdealOfBase.algebraMap_of_valuation_lt_one {ϖ : k} (hϖ : w (algebraMap k Ω ϖ) < 1) : MemIdealSpanSupMaximalIdealOfBase R z (algebraMap k Ω ϖ) :=
  ⟨ϖ, 1, 0, hϖ, one_mem _, fun _ => zero_mem _, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.mul_left (hg : g ∈ R) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R z (g * f) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine ⟨ϖ, g * a₀, fun i => g * a i, hϖ, mul_mem hg ha₀, fun i => mul_mem hg (ha i), ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem MemIdealSpanSupMaximalIdealOfBase.exists_add_mul_eq_mul_of_valuation_le {ϖ ϖ' : k} {a₀ b₀ : Ω} (_hϖ : w (algebraMap k Ω ϖ) < 1) (ha₀ : a₀ ∈ R) (hb₀ : b₀ ∈ R)
    (h : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ)) :
    ∃ c ∈ R, algebraMap k Ω ϖ * a₀ + algebraMap k Ω ϖ' * b₀ = algebraMap k Ω ϖ * c := by
  by_cases h0 : ϖ = 0
  · have h0' : algebraMap k Ω ϖ' = 0 := by
      rw [h0, map_zero, map_zero] at h
      exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    exact ⟨0, zero_mem _, by simp [h0, h0']⟩
  · have hn : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨a₀ + algebraMap k Ω (ϖ' / ϖ) * b₀, add_mem ha₀ (mul_mem (algebraMap_mem_of_valuation_le_one R ?_) hb₀), ?_⟩
    · rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ h (by positivity)
    · have e : algebraMap k Ω ϖ * (algebraMap k Ω ϖ' / algebraMap k Ω ϖ) = algebraMap k Ω ϖ' := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn, mul_one]
      rw [map_div₀, mul_add, ← mul_assoc, e]

theorem MemIdealSpanSupMaximalIdealOfBase.add (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f + g) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  obtain ⟨ϖ', b₀, b, hϖ', hb₀, hb, rfl⟩ := hg
  rcases le_total (w (algebraMap k Ω ϖ')) (w (algebraMap k Ω ϖ)) with h | h
  · obtain ⟨c, hc, e⟩ := MemIdealSpanSupMaximalIdealOfBase.exists_add_mul_eq_mul_of_valuation_le hϖ ha₀ hb₀ h
    refine ⟨ϖ, c, a + b, hϖ, hc, fun i => add_mem (ha i) (hb i), ?_⟩
    rw [← e]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · obtain ⟨c, hc, e⟩ := MemIdealSpanSupMaximalIdealOfBase.exists_add_mul_eq_mul_of_valuation_le hϖ' hb₀ ha₀ h
    refine ⟨ϖ', c, a + b, hϖ', hc, fun i => add_mem (ha i) (hb i), ?_⟩
    rw [← e]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem MemIdealSpanSupMaximalIdealOfBase.sub (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f - g) := by
  have := hf.add (MemIdealSpanSupMaximalIdealOfBase.mul_left (neg_mem (one_mem R)) hg)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

theorem MemIdealSpanSupMaximalIdealOfBase.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, MemIdealSpanSupMaximalIdealOfBase R z (F a)) :
    MemIdealSpanSupMaximalIdealOfBase R z (∑ a ∈ s, F a) :=
  Finset.sum_induction F (MemIdealSpanSupMaximalIdealOfBase R z) (fun _ _ => MemIdealSpanSupMaximalIdealOfBase.add) MemIdealSpanSupMaximalIdealOfBase.zero h

theorem MemIdealSpanSupMaximalIdealOfBase.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (h : R ≤ R') (hz : ∀ i, MemIdealSpanSupMaximalIdealOfBase R' z' (z i))
    (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R' z' f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  rw [mul_comm (algebraMap k Ω ϖ)]
  exact (MemIdealSpanSupMaximalIdealOfBase.mul_left (h ha₀) (MemIdealSpanSupMaximalIdealOfBase.algebraMap_of_valuation_lt_one hϖ)).add
    (MemIdealSpanSupMaximalIdealOfBase.sum _ fun i _ => MemIdealSpanSupMaximalIdealOfBase.mul_left (h (ha i)) (hz i))

theorem MemIdealSpanSupMaximalIdealOfBase.mem_of_forall_mem (hz : ∀ i, z i ∈ R) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : f ∈ R := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact add_mem (mul_mem (algebraMap_mem_of_valuation_le_one R hϖ.le) ha₀)
    (sum_mem fun i _ => mul_mem (ha i) (hz i))

theorem MemIdealSpanSupMaximalIdealOfBase.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : w f < 1 := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.valuation_lt_one hR hz ⟨a, ha, rfl⟩))
  rw [map_mul]
  calc w (algebraMap k Ω ϖ) * w a₀ ≤ w (algebraMap k Ω ϖ) * 1 :=
        mul_le_mul_of_nonneg_left (hR _ ha₀) (by positivity)
    _ < 1 := by rwa [mul_one]

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

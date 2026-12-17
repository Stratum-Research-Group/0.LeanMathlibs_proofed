import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {R R' : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (h : MemIdealSpan R z f) : MemIdealSpanSupMaximalIdealOfBase R z f := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨0, 0, a, by simp, zero_mem _, ha, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.generator [DecidableEq ι] (i : ι) : MemIdealSpanSupMaximalIdealOfBase R z (z i) := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.generator i)

theorem MemIdealSpanSupMaximalIdealOfBase.mono (h : R ≤ R') (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R' z f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact ⟨ϖ, a₀, a, hϖ, h ha₀, fun i => h (ha i), rfl⟩

theorem MemIdealSpanSupMaximalIdealOfBase.mul_left (hg : g ∈ R) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R z (g * f) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine ⟨ϖ, g * a₀, fun i => g * a i, hϖ, mul_mem hg ha₀, fun i => mul_mem hg (ha i), ?_⟩
  rw [mul_add, Finset.mul_sum]; congr 1 <;> [ring; exact Finset.sum_congr rfl fun i _ => by ring]

theorem MemIdealSpanSupMaximalIdealOfBase.add (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f + g) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  obtain ⟨ϖ', b₀, b, hϖ', hb₀, hb, rfl⟩ := hg
  wlog hle : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ) generalizing ϖ ϖ' a₀ b₀ a b
  · have := this ϖ' b₀ b hϖ' hb₀ hb ϖ a₀ a hϖ ha₀ ha (le_of_not_ge hle)
    rwa [add_comm] at this
  by_cases h0 : ϖ = 0
  · subst h0
    have : ϖ' = 0 := by
      by_contra h; simp [h] at hle
    subst this
    exact ⟨0, 0, a + b, by simp, zero_mem _, fun i => add_mem (ha i) (hb i), by
      simp [Finset.sum_add_distrib, add_mul]⟩
  have hq : w (algebraMap k Ω (ϖ' / ϖ)) ≤ 1 := by
    rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ hle zero_le
  have hqR : algebraMap k Ω (ϖ' / ϖ) ∈ R := ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one R hq
  refine ⟨ϖ, a₀ + algebraMap k Ω (ϖ' / ϖ) * b₀, a + b, hϖ, add_mem ha₀ (mul_mem hqR hb₀),
    fun i => add_mem (ha i) (hb i), ?_⟩
  have hne : algebraMap k Ω ϖ ≠ 0 := by simpa using h0
  have e : algebraMap k Ω ϖ * (algebraMap k Ω (ϖ' / ϖ) * b₀) = algebraMap k Ω ϖ' * b₀ := by
    rw [map_div₀]; field_simp
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, e]; ring

theorem MemIdealSpanSupMaximalIdealOfBase.zero : MemIdealSpanSupMaximalIdealOfBase R z 0 := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.zero

theorem MemIdealSpanSupMaximalIdealOfBase.sub (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f - g) := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact MemIdealSpanSupMaximalIdealOfBase.add hf (MemIdealSpanSupMaximalIdealOfBase.mul_left (neg_mem (one_mem _)) hg)

theorem MemIdealSpanSupMaximalIdealOfBase.algebraMap_mul_of_mem {ϖ : k} (hϖ : w (algebraMap k Ω ϖ) < 1) {a : Ω} (ha : a ∈ R) :
    MemIdealSpanSupMaximalIdealOfBase R z (algebraMap k Ω ϖ * a) :=
  ⟨ϖ, a, 0, hϖ, ha, fun _ => zero_mem _, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, MemIdealSpanSupMaximalIdealOfBase R z (F a)) :
    MemIdealSpanSupMaximalIdealOfBase R z (∑ a ∈ s, F a) :=
  Finset.sum_induction F (MemIdealSpanSupMaximalIdealOfBase R z) (fun _ _ => MemIdealSpanSupMaximalIdealOfBase.add) MemIdealSpanSupMaximalIdealOfBase.zero h

theorem MemIdealSpanSupMaximalIdealOfBase.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (hz : ∀ i, MemIdealSpanSupMaximalIdealOfBase R z' (z i)) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) :
    MemIdealSpanSupMaximalIdealOfBase R z' f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact MemIdealSpanSupMaximalIdealOfBase.add (MemIdealSpanSupMaximalIdealOfBase.algebraMap_mul_of_mem hϖ ha₀) (MemIdealSpanSupMaximalIdealOfBase.sum _ fun i _ => MemIdealSpanSupMaximalIdealOfBase.mul_left (ha i) (hz i))

theorem memIdealSpanSupMaximalIdealOfBase_iff_exists_memIdealSpan : MemIdealSpanSupMaximalIdealOfBase R z f ↔ ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧
    MemIdealSpan R (Sum.elim (fun _ : Unit => algebraMap k Ω ϖ) z) f := by
  constructor
  · rintro ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩
    refine ⟨ϖ, hϖ, Sum.elim (fun _ => a₀) a, ?_, ?_⟩
    · rintro (_ | i); exacts [ha₀, ha i]
    · rw [Fintype.sum_sum_type]; simp [mul_comm]
  · rintro ⟨ϖ, hϖ, a, ha, rfl⟩
    refine ⟨ϖ, a (Sum.inl ()), fun i => a (Sum.inr i), hϖ, ha _, fun i => ha _, ?_⟩
    rw [Fintype.sum_sum_type]; simp [mul_comm]

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation

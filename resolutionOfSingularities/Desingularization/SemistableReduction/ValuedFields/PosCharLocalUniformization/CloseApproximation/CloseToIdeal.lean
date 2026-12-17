import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem CloseToIdeal.of_mem (h : initialIdeal R z f) : initialIdealCenter R z f := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨0, 0, a, by simp, zero_mem _, ha, by simp⟩

theorem CloseToIdeal.of_generator [DecidableEq ι] (i : ι) : initialIdealCenter R z (z i) := CloseToIdeal.of_mem (initialIdeal.of_mem_generators i)

theorem CloseToIdeal.mono (h : R ≤ R') (hf : initialIdealCenter R z f) : initialIdealCenter R' z f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact ⟨ϖ, a₀, a, hϖ, h ha₀, fun i => h (ha i), rfl⟩

theorem CloseToIdeal.mul_left (hg : g ∈ R) (hf : initialIdealCenter R z f) : initialIdealCenter R z (g * f) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine ⟨ϖ, g * a₀, fun i => g * a i, hϖ, mul_mem hg ha₀, fun i => mul_mem hg (ha i), ?_⟩
  rw [mul_add, Finset.mul_sum]; congr 1 <;> [ring; exact Finset.sum_congr rfl fun i _ => by ring]

theorem CloseToIdeal.add (hf : initialIdealCenter R z f) (hg : initialIdealCenter R z g) : initialIdealCenter R z (f + g) := by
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
  have hqR : algebraMap k Ω (ϖ' / ϖ) ∈ R := ValuationSubringAdjoin.algebraMap_mem_of_le R hq
  refine ⟨ϖ, a₀ + algebraMap k Ω (ϖ' / ϖ) * b₀, a + b, hϖ, add_mem ha₀ (mul_mem hqR hb₀),
    fun i => add_mem (ha i) (hb i), ?_⟩
  have hne : algebraMap k Ω ϖ ≠ 0 := by simpa using h0
  have e : algebraMap k Ω ϖ * (algebraMap k Ω (ϖ' / ϖ) * b₀) = algebraMap k Ω ϖ' * b₀ := by
    rw [map_div₀]; field_simp
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, e]; ring

theorem CloseToIdeal.zero : initialIdealCenter R z 0 := CloseToIdeal.of_mem Desingularization.SemistableReduction.RegularModels.LocalUniformization.initialIdeal.zero

theorem CloseToIdeal.sub (hf : initialIdealCenter R z f) (hg : initialIdealCenter R z g) : initialIdealCenter R z (f - g) := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact CloseToIdeal.add hf (CloseToIdeal.mul_left (neg_mem (one_mem _)) hg)

theorem CloseToIdeal.const {ϖ : k} (hϖ : w (algebraMap k Ω ϖ) < 1) {a : Ω} (ha : a ∈ R) :
    initialIdealCenter R z (algebraMap k Ω ϖ * a) :=
  ⟨ϖ, a, 0, hϖ, ha, fun _ => zero_mem _, by simp⟩

theorem CloseToIdeal.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, initialIdealCenter R z (F a)) :
    initialIdealCenter R z (∑ a ∈ s, F a) :=
  Finset.sum_induction F (initialIdealCenter R z) (fun _ _ => CloseToIdeal.add) CloseToIdeal.zero h

theorem CloseToIdeal.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (hz : ∀ i, initialIdealCenter R z' (z i)) (hf : initialIdealCenter R z f) :
    initialIdealCenter R z' f := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  exact CloseToIdeal.add (CloseToIdeal.const hϖ ha₀) (CloseToIdeal.sum _ fun i _ => CloseToIdeal.mul_left (ha i) (hz i))

theorem closeToIdeal_iff : initialIdealCenter R z f ↔ ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧
    initialIdeal R (Sum.elim (fun _ : Unit => algebraMap k Ω ϖ) z) f := by
  constructor
  · rintro ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩
    refine ⟨ϖ, hϖ, Sum.elim (fun _ => a₀) a, ?_, ?_⟩
    · rintro (_ | i); exacts [ha₀, ha i]
    · rw [Fintype.sum_sum_type]; simp [mul_comm]
  · rintro ⟨ϖ, hϖ, a, ha, rfl⟩
    refine ⟨ϖ, a (Sum.inl ()), fun i => a (Sum.inr i), hϖ, ha _, fun i => ha _, ?_⟩
    rw [Fintype.sum_sum_type]; simp [mul_comm]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation

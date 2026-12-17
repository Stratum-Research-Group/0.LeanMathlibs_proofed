import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.DvrOfUniformizer

open scoped NNReal
namespace Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure

variable {A Eb : Type*} [CommRing A] [IsDomain A] [Field Eb] (v : Valuation Eb ℝ≥0) (E : Subfield Eb) (j : A →+* Eb)

theorem irreducible_of_map_eq_uniformizer (hj : Function.Injective j) (him : ∀ x, (∃ y, j y = x) ↔ (x ∈ E ∧ v x ≤ 1))
    (ϖ : Eb) (h0 : ϖ ≠ 0) (hlt : v ϖ < 1)
    (unif : ∀ x ∈ E, v x < 1 → ∃ y ∈ E, v y ≤ 1 ∧ x = ϖ * y) {p : A} (hp : j p = ϖ) : Irreducible p := by
  have hdiv : ∀ a : A, ¬ IsUnit a → ∃ a', a = p * a' := by
    intro a ha
    have hle := (him (j a)).1 ⟨a, rfl⟩
    have hl : v (j a) < 1 := lt_of_le_of_ne hle.2 fun h => ha (isUnit_of_valuation_eq_one v E j hj him h)
    obtain ⟨y, hyE, hy1, hy⟩ := unif _ hle.1 hl
    obtain ⟨a', ha'⟩ := (him y).2 ⟨hyE, hy1⟩
    exact ⟨a', hj (by rw [map_mul, hp, ha', hy])⟩
  have hpu : ¬ IsUnit p := fun h => by
    have := valuation_eq_one_of_isUnit v E j him h
    rw [hp] at this
    exact absurd this (ne_of_lt hlt)
  have hp0 : p ≠ 0 := fun h => h0 (by rw [← hp, h, map_zero])
  refine ⟨hpu, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨a', rfl⟩ := hdiv a hcon.1
  obtain ⟨b', rfl⟩ := hdiv b hcon.2
  have h1 : p * 1 = p * (p * (a' * b')) := by
    calc p * 1 = p := mul_one p
      _ = p * a' * (p * b') := hab
      _ = p * (p * (a' * b')) := by ring
  exact hpu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h1).symm)

end Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure

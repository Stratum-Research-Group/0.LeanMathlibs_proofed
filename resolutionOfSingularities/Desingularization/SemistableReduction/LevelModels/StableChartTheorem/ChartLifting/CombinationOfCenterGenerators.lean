import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.UnramifiedMaximalIdeal
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ResidueVariableApproximation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.PositiveCharUniformization

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}

def IsCombinationOfCenterGenerators (Rc : Subalgebra vC.integer L) {r c : ℕ} (x : Fin (r + 1) → L) (y : Fin c → L) (g : L) : Prop :=
  ∃ (ϖ : C) (a₀ : L) (a : Fin (r + 1) → L) (b : Fin c → L), vC ϖ < 1 ∧ a₀ ∈ Rc ∧ (∀ i, a i ∈ Rc) ∧ (∀ j, b j ∈ Rc) ∧
    g = algebraMap C L ϖ * a₀ + ∑ i, a i * x i + ∑ j, b j * y j

variable {Rc : Subalgebra vC.integer L} {r c : ℕ} {x : Fin (r + 1) → L} {y : Fin c → L}

theorem algebraMap_mem_of_le_one (Rc : Subalgebra vC.integer L) {γ : C} (h : vC γ ≤ 1) : algebraMap C L γ ∈ Rc :=
  Rc.algebraMap_mem (⟨γ, h⟩ : vC.integer)

theorem isCombinationOfCenterGenerators_zero : IsCombinationOfCenterGenerators Rc x y 0 :=
  ⟨0, 0, 0, 0, by simp, Rc.zero_mem, fun _ => Rc.zero_mem, fun _ => Rc.zero_mem, by simp⟩

theorem exists_algebraMap_mul_add_eq_of_le {ϖ₁ ϖ₂ : C} (h : vC ϖ₁ ≤ vC ϖ₂) {a₁ a₂ : L} (h₁ : a₁ ∈ Rc) (h₂ : a₂ ∈ Rc) :
    ∃ a₀ ∈ Rc, algebraMap C L ϖ₁ * a₁ + algebraMap C L ϖ₂ * a₂ = algebraMap C L ϖ₂ * a₀ := by
  by_cases h0 : ϖ₂ = 0
  · have : ϖ₁ = 0 := by
      rw [h0, map_zero] at h
      exact (Valuation.zero_iff _).1 (le_antisymm h zero_le')
    exact ⟨0, Rc.zero_mem, by simp [h0, this]⟩
  · have hq : vC (ϖ₁ / ϖ₂) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le'
    refine ⟨algebraMap C L (ϖ₁ / ϖ₂) * a₁ + a₂, Rc.add_mem (Rc.mul_mem (algebraMap_mem_of_le_one Rc hq) h₁) h₂, ?_⟩
    have h0' : algebraMap C L ϖ₂ ≠ 0 := (_root_.map_ne_zero _).2 h0
    rw [map_div₀]
    field_simp

theorem isCombinationOfCenterGenerators_add {g g' : L} (h : IsCombinationOfCenterGenerators Rc x y g) (h' : IsCombinationOfCenterGenerators Rc x y g') : IsCombinationOfCenterGenerators Rc x y (g + g') := by
  obtain ⟨ϖ, a₀, a, b, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨ϖ', a₀', a', b', h1', h2', h3', h4', rfl⟩ := h'
  have key : ∃ (ϖ'' : C) (a₀'' : L), vC ϖ'' < 1 ∧ a₀'' ∈ Rc ∧
      algebraMap C L ϖ * a₀ + algebraMap C L ϖ' * a₀' = algebraMap C L ϖ'' * a₀'' := by
    rcases le_total (vC ϖ) (vC ϖ') with hl | hl
    · obtain ⟨z, hz, e⟩ := exists_algebraMap_mul_add_eq_of_le hl h2 h2'
      exact ⟨ϖ', z, h1', hz, e⟩
    · obtain ⟨z, hz, e⟩ := exists_algebraMap_mul_add_eq_of_le hl h2' h2
      exact ⟨ϖ, z, h1, hz, by rw [add_comm]; exact e⟩
  obtain ⟨ϖ'', a₀'', k1, k2, k3⟩ := key
  refine ⟨ϖ'', a₀'', a + a', b + b', k1, k2, fun i => Rc.add_mem (h3 i) (h3' i),
    fun j => Rc.add_mem (h4 j) (h4' j), ?_⟩
  rw [← k3]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem isCombinationOfCenterGenerators_mul {e g : L} (he : e ∈ Rc) (h : IsCombinationOfCenterGenerators Rc x y g) : IsCombinationOfCenterGenerators Rc x y (e * g) := by
  obtain ⟨ϖ, a₀, a, b, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨ϖ, e * a₀, fun i => e * a i, fun j => e * b j, h1, Rc.mul_mem he h2,
    fun i => Rc.mul_mem he (h3 i), fun j => Rc.mul_mem he (h4 j), ?_⟩
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem isCombinationOfCenterGenerators_semistableVar (i : Fin (r + 1)) : IsCombinationOfCenterGenerators Rc x y (x i) := by
  classical
  refine ⟨0, 0, Pi.single i 1, 0, by simp, Rc.zero_mem, fun j => ?_, fun _ => Rc.zero_mem, ?_⟩
  · by_cases h : j = i
    · subst h; simp [Rc.one_mem]
    · simp [Pi.single_eq_of_ne h, Rc.zero_mem]
  · simp [Pi.single_apply]

theorem isCombinationOfCenterGenerators_smallVar (j : Fin c) : IsCombinationOfCenterGenerators Rc x y (y j) := by
  classical
  refine ⟨0, 0, 0, Pi.single j 1, by simp, Rc.zero_mem, fun _ => Rc.zero_mem, fun i => ?_, ?_⟩
  · by_cases h : i = j
    · subst h; simp [Rc.one_mem]
    · simp [Pi.single_eq_of_ne h, Rc.zero_mem]
  · simp [Pi.single_apply]

theorem isCombinationOfCenterGenerators_algebraMap_mul {ϖ : C} (h : vC ϖ < 1) {a : L} (ha : a ∈ Rc) : IsCombinationOfCenterGenerators Rc x y (algebraMap C L ϖ * a) :=
  ⟨ϖ, a, 0, 0, h, ha, fun _ => Rc.zero_mem, fun _ => Rc.zero_mem, by simp⟩

end Desingularization.SemistableReduction.LevelSubrings

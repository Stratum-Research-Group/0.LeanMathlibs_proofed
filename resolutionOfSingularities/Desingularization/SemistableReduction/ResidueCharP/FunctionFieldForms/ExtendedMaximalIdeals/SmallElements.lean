import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BlowupChartData
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_span_singleton_iff {C : Subalgebra g.vE.integer K} {a y : K} :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {a} ↔ ∃ z ∈ C, y = z * a := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨z, z.2, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨z, hz⟩, rfl⟩

theorem mem_span_singleton_iff_of_valuation {k F : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field F] [Algebra k F] {C : Subalgebra vk.integer F} {a y : F} :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {a} ↔ ∃ z ∈ C, y = z * a := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨z, z.2, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨z, hz⟩, rfl⟩

theorem exists_valuation_le_one_mul_of_le (g : RankOneBase kk) {a a' : g.Eb} (h : g.vE a ≤ g.vE a') : ∃ e, g.vE e ≤ 1 ∧ a = e * a' := by
  by_cases h0 : a' = 0
  · subst h0
    rw [map_zero] at h
    have : a = 0 := (Valuation.zero_iff g.vE).1 (le_antisymm h zero_le')
    exact ⟨1, by rw [map_one], by rw [this, mul_zero]⟩
  · refine ⟨a / a', ?_, by field_simp⟩
    rw [map_div₀]
    exact div_le_one_of_le₀ h zero_le'

def IsSmall (C : Subalgebra g.vE.integer K) (y : K) : Prop :=
  ∃ c : g.Eb, g.vE c < 1 ∧ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c}

theorem IsSmall.mem_span_of_valuation_le {C : Subalgebra g.vE.integer K} {y : K} {c c' : g.Eb} (h : g.vE c ≤ g.vE c')
    (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c}) : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c'} := by
  obtain ⟨z, hz, rfl⟩ := mem_span_singleton_iff.1 hy
  obtain ⟨e, he, rfl⟩ := exists_valuation_le_one_mul_of_le g h
  exact mem_span_singleton_iff.2 ⟨z * algebraMap g.Eb K e, mul_mem hz (algebraMap_valuedField_mem_subalgebra_of_valuation_le_one C he), by rw [map_mul]; ring⟩

theorem IsSmall.add {C : Subalgebra g.vE.integer K} {y y' : K} (hy : IsSmall C y) (hy' : IsSmall C y') : IsSmall C (y + y') := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨c', hc', h'⟩ := hy'
  rcases le_total (g.vE c) (g.vE c') with hl | hl
  · exact ⟨c', hc', Submodule.add_mem _ (IsSmall.mem_span_of_valuation_le hl h) h'⟩
  · exact ⟨c, hc, Submodule.add_mem _ h (IsSmall.mem_span_of_valuation_le hl h')⟩

theorem IsSmall.mul {C : Subalgebra g.vE.integer K} {y z : K} (hz : z ∈ C) (hy : IsSmall C y) : IsSmall C (z * y) := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨w, hw, rfl⟩ := mem_span_singleton_iff.1 h
  exact ⟨c, hc, mem_span_singleton_iff.2 ⟨z * w, mul_mem hz hw, by ring⟩⟩

theorem IsSmall.zero (C : Subalgebra g.vE.integer K) : IsSmall C 0 :=
  ⟨0, by rw [map_zero]; exact zero_lt_one, Submodule.zero_mem _⟩

theorem IsSmall.algebraMap_mul_of_valuation_lt_one {C : Subalgebra g.vE.integer K} {c : g.Eb} (hc : g.vE c < 1) {z : K} (hz : z ∈ C) :
    IsSmall C (algebraMap g.Eb K c * z) :=
  ⟨c, hc, mem_span_singleton_iff.2 ⟨z, hz, by ring⟩⟩

def maximalIdealExtension (C : Subalgebra g.vE.integer K) : Ideal C where
  carrier := {y | IsSmall C (y : K)}
  add_mem' := fun ha hb => IsSmall.add ha hb
  zero_mem' := IsSmall.zero C
  smul_mem' := fun c _ hx => IsSmall.mul c.2 hx

theorem IsSmall.pow_of_isSmall_sub {C : Subalgebra g.vE.integer K} {x y : K} (hx : x ∈ C) (hy : y ∈ C) (h : IsSmall C (x - y)) (m : ℕ)
    (hm : IsSmall C (x ^ m)) : IsSmall C (y ^ m) := by
  have e : Ideal.Quotient.mk (maximalIdealExtension C) ⟨x, hx⟩ = Ideal.Quotient.mk (maximalIdealExtension C) ⟨y, hy⟩ := Ideal.Quotient.eq.2 h
  have e2 : Ideal.Quotient.mk (maximalIdealExtension C) (⟨y, hy⟩ ^ m) = 0 := by
    rw [map_pow, ← e, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm
  exact Ideal.Quotient.eq_zero_iff_mem.1 e2

theorem IsSmall.exists_pow_mem_span {C : Subalgebra g.vE.integer K} {y : K} (hy : IsSmall C y) {ϖ : g.Eb} (h0 : ϖ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ y ^ N ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K ϖ} := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨w, hw, rfl⟩ := mem_span_singleton_iff.1 h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff g.vE).mpr h0)) hc
  obtain ⟨e, he, hce⟩ := exists_valuation_le_one_mul_of_le g (a := c ^ (N + 1)) (a' := ϖ) (by
    rw [map_pow, pow_succ]
    exact (mul_le_of_le_one_right' hc.le).trans hN.le)
  refine ⟨N + 1, Nat.succ_pos _, mem_span_singleton_iff.2 ⟨w ^ (N + 1) * algebraMap g.Eb K e, mul_mem (pow_mem hw _) (algebraMap_valuedField_mem_subalgebra_of_valuation_le_one C he), ?_⟩⟩
  rw [mul_pow, ← map_pow, hce, map_mul]; ring

end
end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

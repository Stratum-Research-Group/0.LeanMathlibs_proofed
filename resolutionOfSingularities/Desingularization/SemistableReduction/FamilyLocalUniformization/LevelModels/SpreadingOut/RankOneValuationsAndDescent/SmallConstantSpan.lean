import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BlowupChartData
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_span_singleton_iff {C : Subalgebra g.vE.integer K} {a y : K} :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {a} ↔ ∃ z ∈ C, y = z * a := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨z, z.2, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨z, hz⟩, rfl⟩

theorem mem_spanIn_singleton_iff {F : Type u} [Field F] [Algebra kk F] {C : Subalgebra kk F} {a y : F} :
    y ∈ Desingularization.LogRegularModels.spanIn C {a} ↔ ∃ z ∈ C, y = z * a := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨z, z.2, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨z, hz⟩, rfl⟩

theorem exists_eq_mul_of_valuation_le (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {a a' : g.Eb} (h : g.vE a ≤ g.vE a') : ∃ e, g.vE e ≤ 1 ∧ a = e * a' := by
  by_cases h0 : a' = 0
  · subst h0
    rw [map_zero] at h
    have ha : a = 0 := (Valuation.zero_iff g.vE).1 (le_antisymm h zero_le')
    exact ⟨1, by rw [map_one], by rw [ha, mul_zero]⟩
  · refine ⟨a / a', ?_, by field_simp⟩
    rw [map_div₀]
    exact div_le_one_of_le₀ h zero_le'

def MemSpanSmallConstant (C : Subalgebra g.vE.integer K) (y : K) : Prop :=
  ∃ c : g.Eb, g.vE c < 1 ∧ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c}

theorem MemSpanSmallConstant.mem_span_of_valuation_le {C : Subalgebra g.vE.integer K} {y : K} {c c' : g.Eb} (h : g.vE c ≤ g.vE c')
    (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c}) : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K c'} := by
  obtain ⟨z, hz, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.1 hy
  obtain ⟨e, he, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_eq_mul_of_valuation_le g h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.2 ⟨z * algebraMap g.Eb K e, mul_mem hz (_root_.Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one C he), by rw [map_mul]; ring⟩

theorem MemSpanSmallConstant.add {C : Subalgebra g.vE.integer K} {y y' : K} (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C y) (hy' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C y') : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (y + y') := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨c', hc', h'⟩ := hy'
  rcases le_total (g.vE c) (g.vE c') with hl | hl
  · exact ⟨c', hc', Submodule.add_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.mem_span_of_valuation_le hl h) h'⟩
  · exact ⟨c, hc, Submodule.add_mem _ h (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.mem_span_of_valuation_le hl h')⟩

theorem MemSpanSmallConstant.mul_left {C : Subalgebra g.vE.integer K} {y z : K} (hz : z ∈ C) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C y) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (z * y) := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨w, hw, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.1 h
  exact ⟨c, hc, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.2 ⟨z * w, mul_mem hz hw, by ring⟩⟩

theorem MemSpanSmallConstant.zero (C : Subalgebra g.vE.integer K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C 0 :=
  ⟨0, by rw [map_zero]; exact zero_lt_one, Submodule.zero_mem _⟩

theorem MemSpanSmallConstant.algebraMap_mul {C : Subalgebra g.vE.integer K} {c : g.Eb} (hc : g.vE c < 1) {z : K} (hz : z ∈ C) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (algebraMap g.Eb K c * z) :=
  ⟨c, hc, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.2 ⟨z, hz, by ring⟩⟩

def baseMaximalIdeal (C : Subalgebra g.vE.integer K) : Ideal C where
  carrier := {y | MemSpanSmallConstant C (y : K)}
  add_mem' := fun ha hb => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.add ha hb
  zero_mem' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.zero C
  smul_mem' := fun c _ hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant.mul_left c.2 hx

theorem MemSpanSmallConstant.pow_of_pow_of_sub {C : Subalgebra g.vE.integer K} {x y : K} (hx : x ∈ C) (hy : y ∈ C) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (x - y)) (m : ℕ)
    (hm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (x ^ m)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C (y ^ m) := by
  have e : Ideal.Quotient.mk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseMaximalIdeal C) ⟨x, hx⟩ = Ideal.Quotient.mk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseMaximalIdeal C) ⟨y, hy⟩ := Ideal.Quotient.eq.2 h
  have e2 : Ideal.Quotient.mk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseMaximalIdeal C) (⟨y, hy⟩ ^ m) = 0 := by
    rw [map_pow, ← e, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm
  exact Ideal.Quotient.eq_zero_iff_mem.1 e2

theorem MemSpanSmallConstant.exists_pow_mem_span {C : Subalgebra g.vE.integer K} {y : K} (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.MemSpanSmallConstant C y) {ϖ : g.Eb} (h0 : ϖ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ y ^ N ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C {algebraMap g.Eb K ϖ} := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨w, hw, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.1 h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff g.vE).mpr h0)) hc
  obtain ⟨e, he, hce⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_eq_mul_of_valuation_le g (a := c ^ (N + 1)) (a' := ϖ) (by
    rw [map_pow, pow_succ]
    exact (mul_le_of_le_one_right' hc.le).trans hN.le)
  refine ⟨N + 1, Nat.succ_pos _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.2 ⟨w ^ (N + 1) * algebraMap g.Eb K e, mul_mem (pow_mem hw _) (_root_.Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one C he), ?_⟩⟩
  rw [mul_pow, ← map_pow, hce, map_mul]; ring

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldFormOver.exists_inclusion_eq_algebraMap_of_mem_subfield (L : FunctionFieldFormOver g B K) (x : g.Eb) (hx : x ∈ L.E) : ∃ y : L.FormField, L.incl y = algebraMap g.Eb K x :=
  ⟨algebraMap L.E L.FormField ⟨x, hx⟩, L.compat ⟨x, hx⟩⟩

def FunctionFieldFormOver.integerImage (L : FunctionFieldFormOver g B K) : Set L.FormField := {y | ∃ x ∈ L.E, g.vE x ≤ 1 ∧ L.incl y = algebraMap g.Eb K x}

theorem FunctionFieldFormOver.inclusion_uniformizerForm (L : FunctionFieldFormOver g B K) : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.compat L.subfieldUniformizer

theorem FunctionFieldFormOver.mem_integerImage_iff (L : FunctionFieldFormOver g B K) (y : L.FormField) : y ∈ L.integerImage ↔ ∃ c : L.valuation.integer, algebraMap L.valuation.integer L.FormField c = y := by
  constructor
  · rintro ⟨x, hx, h1, hy⟩
    refine ⟨⟨⟨x, hx⟩, h1⟩, L.incl.injective ?_⟩
    rw [hy]
    exact L.compat ⟨x, hx⟩
  · rintro ⟨c, rfl⟩
    exact ⟨((c : L.E) : g.Eb), (c : L.E).2, c.2, L.compat (c : L.E)⟩

theorem FunctionFieldFormOver.integerImage_subset (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : L.integerImage ⊆ S := fun y hy => by
  obtain ⟨c, rfl⟩ := (L.mem_integerImage_iff y).1 hy
  exact S.algebraMap_mem c

end

theorem RankOneBase.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one {kk : Type u} [Field kk] (g : RankOneBase kk) (x : g.Eb) (hx : g.vE x ≤ 1) :
    ∃ c ∈ g.E₀, (c = 0 ∨ g.vE c = 1) ∧ g.vE (x - c) < 1 := by
  obtain ⟨c, hc, hxc⟩ := g.full x hx
  by_cases h : g.vE c < 1
  · refine ⟨0, g.E₀.zero_mem, Or.inl rfl, ?_⟩
    have e : x - 0 = (x - c) + c := by ring
    rw [e]
    exact g.vE.map_add_lt hxc h
  · refine ⟨c, hc, Or.inr (le_antisymm ?_ (not_lt.mp h)), hxc⟩
    have e : c = x - (x - c) := by ring
    rw [e]
    exact le_trans (g.vE.map_sub _ _) (max_le hx hxc.le)

end Desingularization.SemistableReduction.LevelIdeals

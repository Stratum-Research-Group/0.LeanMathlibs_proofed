import Mathlib
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure RankOneBase (kk : Type u) [Field kk] where
  Eb : Type u
  [instFieldValuedField : Field Eb]
  vE : Valuation Eb ℝ≥0
  ground : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vE
  ρ : vE.integer →+* kk
  ρ_surj : Function.Surjective ρ
  ρ_ker : ∀ x : vE.integer, ρ x = 0 ↔ vE (x : Eb) < 1
  F₀ : Subfield Eb
  E₀ : Subfield Eb
  le₀ : F₀ ≤ E₀
  algc : ∀ x : Eb, IsAlgebraic F₀ x
  π : Eb
  π_mem : π ∈ F₀
  π_ne : π ≠ 0
  π_lt : vE π < 1
  nrm : ((vE π : ℝ≥0) : ℝ) = Real.exp (-1)
  unif : ∀ x ∈ E₀, vE x < 1 → ∃ y ∈ E₀, vE y ≤ 1 ∧ x = π * y
  full : ∀ x : Eb, vE x ≤ 1 → ∃ c ∈ E₀, vE (x - c) < 1

attribute [instance] RankOneBase.instFieldValuedField

theorem RankOneBase.uniformizer_mem_discreteSubfield {kk : Type u} [Field kk] (g : RankOneBase kk) : g.π ∈ g.E₀ := g.le₀ g.π_mem

theorem RankOneBase.isAlgebraic_discreteSubfield {kk : Type u} [Field kk] (g : RankOneBase kk) (x : g.Eb) : IsAlgebraic g.E₀ x := by
  obtain ⟨q, hq, hx⟩ := g.algc x
  refine ⟨q.map (Subfield.inclusion g.le₀),
    (Polynomial.map_ne_zero_iff (Subfield.inclusion g.le₀).injective).2 hq, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hx

theorem RankOneBase.exists_eq_uniformizer_mul_of_mem_baseSubfield {kk : Type u} [Field kk] (g : RankOneBase kk) (x : g.Eb) (hx : x ∈ g.F₀) (h : g.vE x < 1) :
    ∃ y ∈ g.F₀, g.vE y ≤ 1 ∧ x = g.π * y := by
  obtain ⟨y, -, hy, rfl⟩ := g.unif x (g.le₀ hx) h
  refine ⟨y, ?_, hy, rfl⟩
  have e : y = g.π⁻¹ * (g.π * y) := (inv_mul_cancel_left₀ g.π_ne y).symm
  rw [e]
  exact g.F₀.mul_mem (g.F₀.inv_mem g.π_mem) hx

theorem RankOneBase.valuation_natCast_lt_one_of_charP {kk : Type u} [Field kk] (g : RankOneBase kk) (p : ℕ) [CharP kk p] :
    g.vE (p : g.Eb) < 1 := by
  have h := (g.ρ_ker (p : g.vE.integer)).1 (by rw [map_natCast]; exact CharP.cast_eq_zero kk p)
  simpa using h

def IsRankOneBaseFor {kk : Type u} [Field kk] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (g : RankOneBase kk) (ι : O →+* g.Eb) : Prop :=
  Function.Injective ι ∧
    (∀ x : g.Eb, x ∈ g.F₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) ∧
    (∀ a : O, g.vE (ι a) ≤ 1 ∧ (g.vE (ι a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)) ∧
    (∀ x ∈ g.F₀, g.vE x ≤ 1 → ∃ a : O, ι a = x) ∧
    ∃ ϖ : O, Irreducible ϖ ∧ ι ϖ = g.π

def ExistsRankOneBaseFor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    (p : O) ∈ IsLocalRing.maximalIdeal O →
    ∃ (kk : Type u) (_ : Field kk) (_ : IsAlgClosed kk) (_ : CharP kk p) (g : RankOneBase kk) (ι : O →+* g.Eb), IsRankOneBaseFor O g ι

end Desingularization.SemistableReduction.LevelIdeals

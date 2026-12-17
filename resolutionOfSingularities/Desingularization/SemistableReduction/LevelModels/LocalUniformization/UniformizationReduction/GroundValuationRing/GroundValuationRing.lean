import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.GroundValuationRing
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem algebraMap_groundValuationRing_apply (c : groundValuationRing k w) : algebraMap (groundValuationRing k w) Ω c = algebraMap k Ω (c : k) := rfl

theorem valuation_algebraMap_groundValuationRing_le_one (c : groundValuationRing k w) : w (algebraMap (groundValuationRing k w) Ω c) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 c.2

theorem valuation_le_one_of_mem_adjoin_groundValuationRing {S : Set Ω} (h : ∀ x ∈ S, w x ≤ 1) :
    ∀ f ∈ Algebra.adjoin (groundValuationRing k w) S, w f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact valuation_algebraMap_groundValuationRing_le_one c
  | add x y _ _ hx hy => exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem adjoin_groundValuationRing_subset_intermediateField (F : IntermediateField k Ω) {S : Set Ω} (h : S ⊆ F) :
    (Algebra.adjoin (groundValuationRing k w) S : Set Ω) ⊆ F := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h hx
  | algebraMap c => exact F.algebraMap_mem (c : k)
  | add x y _ _ hx hy => exact F.add_mem hx hy
  | mul x y _ _ hx hy => exact F.mul_mem hx hy

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.GroundValuationRing

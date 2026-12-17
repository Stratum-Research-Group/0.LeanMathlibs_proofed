import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialOfRadicalEqBoundary_of_semistableChartLogCoordinates (hRS : SemistableChartLogCoordinates vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hExponentEqZeroOfIsUnitTerm : LogCharts.ExponentEqZeroOfIsUnitTerm vk) : MonomialOfRadicalEqBoundary vk := by
  intro K _ _ η C p m hp hp0 h hm hm0 hpm
  have hmon := hRS.mon C
  have hx'R : ∀ j, C.x' j ∈ C.R := fun j => by
    have h1 : C.x' j ∈ nonunitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact h1.1
  have hX : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ C.R :=
    C.R.mul_mem (SemistableChartLogCoordinates.algebraMap_mem_of_le_one C.R C.ϖlt.le) (C.R.prod_mem fun j _ => hx'R j)
  have hMonp : C.IsMonomial p := (hmon.2.1 p hp).2 (MonomialOfRadicalEqBoundary.mem_monomials_principalIdeal_of_radical_subset C.R hp hp0 hX (by rw [h]))
  refine ⟨hMonp, ?_, ?_⟩
  rotate_left
  · have hpm' : p ^ 1 ∈ span C.R {m} :=
      (SemistableChartLogCoordinates.mem_span_singleton C.R m _).2 ⟨p / m, hpm, by rw [pow_one, div_mul_cancel₀ p hm0]⟩
    exact (hmon.2.1 m hm).2 (MonomialOfRadicalEqBoundary.mem_monomials_principalIdeal_of_radical_subset C.R hm hm0 hX (by rw [← h]; exact SemistableChartLogCoordinates.radical_singleton_subset_of_pow_mem_span C.R 1 hpm'))
  obtain ⟨-, n, hn⟩ : p ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} := by
    rw [← h]
    exact ⟨hp, 1, (SemistableChartLogCoordinates.mem_span_singleton C.R p _).2 ⟨1, C.R.one_mem, by rw [pow_one, one_mul]⟩⟩
  obtain ⟨c, hc, hpc⟩ := (SemistableChartLogCoordinates.mem_span_singleton C.R _ _).1 hn
  have hx0 : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
  have hx'0 : (∏ j, C.x' j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (C.x'unit j).2.1
  have hfin : p ^ n / ((∏ i, C.x i) * ∏ j, C.x' j) = c * (algebraMap k K C.ϖ / ∏ i, C.x i) := by
    rw [hpc]; field_simp
  exact ⟨n, by rw [hfin]; exact C.R.mul_mem hc C.x0⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

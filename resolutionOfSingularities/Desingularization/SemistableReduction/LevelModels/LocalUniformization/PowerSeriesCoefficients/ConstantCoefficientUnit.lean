import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSubmersive
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DeterminantUnitCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma one_mem_monomials (π : IdealSheaf vk K) (z : Subalgebra vk.integer K) (hπ : π z ⊆ z) : (1 : K) ∈ monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  rw [pow_one]
  have hfz : f ∈ z := hπ hf
  exact Submodule.mem_span_singleton.2 ⟨⟨f, hfz⟩, mul_one f⟩

lemma hasCoeffsIn_one (z : Subalgebra vk.integer K) {σ : Type} : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact z.one_mem
  · exact z.zero_mem

lemma hasUnitCoeff_of_constantCoeff_eq_one (z : Subalgebra vk.integer K) {σ : Type} {F : MvPowerSeries σ K} (h : constantCoeff F = 1) :
    HasUnitCoeff z F := by
  refine ⟨0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h]
  exact ⟨z.one_mem, one_ne_zero, by simpa using z.one_mem⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero

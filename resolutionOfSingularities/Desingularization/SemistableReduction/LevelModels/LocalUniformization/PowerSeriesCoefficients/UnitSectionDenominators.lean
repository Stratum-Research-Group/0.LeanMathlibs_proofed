import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
noncomputable section
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem denominatorsAlongUnitSection (hS : PowerSeriesExtensionProperties vk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel vk) : DenominatorsAlongUnitSection vk := by
  intro K _ _ σ _ τ A B t hτ hM hA hK hV ht b hb c hc x hb0 hx hxl hbx
  obtain ⟨hB, hVX, hVC⟩ := hV
  obtain ⟨n, a, y, hy, h1, hxa⟩ := hE τ A B t hτ hM hA hK hB hVX hVC ht b hb c hc x hb0 hx hxl hbx
  let cst : Fin n → A := fun l => ⟨constantCoeff (y l), by simpa using hy l 0⟩
  let h : B := ∑ l, a l * t (MvPolynomial.C (cst l))
  have hh : ((h : B) : MvPowerSeries σ K) = ∑ l, ((a l : B) : MvPowerSeries σ K) * τ (cst l) := by
    simp [h, hVC]
  refine ⟨(h : MvPowerSeries σ K), h.2, ?_, ?_⟩
  · rw [hh]
    have := congrArg constantCoeff h1
    simp only [map_one, map_sum, map_mul] at this
    simp only [map_sum, map_mul, hτ _]
    exact this.symm
  · rw [hh, Finset.sum_mul]
    refine Subalgebra.sum_mem B fun l _ => ?_
    rw [show ((a l : B) : MvPowerSeries σ K) * τ (cst l) * x = (x * (a l : MvPowerSeries σ K)) * τ (cst l) by ring, ← hVC]
    exact B.mul_mem (hxa l) (t _).2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

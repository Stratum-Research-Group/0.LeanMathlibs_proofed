import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.UnitSeriesExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
universe u

theorem torusExpansion_of_homogeneous_le_local {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hT : TorusPresentationProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (S R : Subalgebra vk.integer K),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor → G.IsHomogeneousSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsInHenselization R S tor.τ := by
  intro K _ _ j G tor S R h hS hSR _
  have hloc : IsLocalizationOf S S := ⟨le_rfl, fun x hx => ⟨x, hx, 1, S.one_mem, isUnitIn_one S, (div_one x).symm⟩⟩
  have hU1 : HasUnitCoeff R (1 : MvPowerSeries (Fin tor.N) K) := ⟨0, by simpa using isUnitIn_one R⟩
  refine ⟨hSR, hT.keeps h hS hloc, 0, 0, 1, Polynomial.X, fun d => by simp, Polynomial.monic_X, fun i => ?_,
    by simp, by simpa using hU1, Subalgebra.zero_mem _, Subalgebra.one_mem _, hU1, fun d => ?_, fun f hf => ?_, ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · simp only [mul_zero, sub_zero, map_zero]
    exact ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩
  · obtain ⟨M, hM⟩ := exists_unitSeries_mul_expansion_mem_polynomialsIn h hS hf
    refine ⟨prodOneAddXPow tor.N M * tor.τ f, le_sup_left (a := polynomialSubalgebra S (Fin tor.N)) (by simpa using hM 0),
      prodOneAddXPow tor.N M, le_sup_left (a := polynomialSubalgebra S (Fin tor.N)) (unitSeries_mem_polynomialsIn S tor.N M), ⟨0, ?_⟩, rfl⟩
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_unitSeries]
    exact isUnitIn_one R
  · obtain ⟨K₀, hK₀, -⟩ := tor.lev
    exact ⟨K₀, hK₀, fun d => by rw [map_zero]; exact K₀.zero_mem⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

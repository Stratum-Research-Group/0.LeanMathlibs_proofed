import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] (g : ValuedGround kk)

noncomputable def ValuedGround.residue (x : g.vE.integer) : kk := (g.res x x.2).choose

theorem ValuedGround.valuation_sub_residue_lt_one (x : g.vE.integer) : g.vE ((x : g.Eb) - algebraMap kk g.Eb (g.residue x)) < 1 := (g.res x x.2).choose_spec

theorem ValuedGround.residue_eq_of_valuation_sub_lt_one (x : g.vE.integer) (c : kk) (h : g.vE ((x : g.Eb) - algebraMap kk g.Eb c) < 1) : g.residue x = c := by
  by_contra hne
  have h1 : g.vE (algebraMap kk g.Eb (g.residue x - c)) = 1 := g.triv _ (sub_ne_zero.mpr hne)
  have h2 : algebraMap kk g.Eb (g.residue x - c) =
      ((x : g.Eb) - algebraMap kk g.Eb c) - ((x : g.Eb) - algebraMap kk g.Eb (g.residue x)) := by rw [map_sub]; ring
  rw [h2] at h1
  have h3 := lt_of_le_of_lt (g.vE.map_sub _ _) (max_lt h (g.valuation_sub_residue_lt_one x))
  rw [h1] at h3
  exact lt_irrefl _ h3

noncomputable def ValuedGround.residueHom : g.vE.integer →+* kk where
  toFun := g.residue
  map_one' := g.residue_eq_of_valuation_sub_lt_one 1 1 (by simp)
  map_zero' := g.residue_eq_of_valuation_sub_lt_one 0 0 (by simp)
  map_add' x y := g.residue_eq_of_valuation_sub_lt_one (x + y) _ (by
    have : ((x + y : g.vE.integer) : g.Eb) - algebraMap kk g.Eb (g.residue x + g.residue y) =
        ((x : g.Eb) - algebraMap kk g.Eb (g.residue x)) + ((y : g.Eb) - algebraMap kk g.Eb (g.residue y)) := by
      rw [map_add]; push_cast; ring
    rw [this]
    exact g.vE.map_add_lt (g.valuation_sub_residue_lt_one x) (g.valuation_sub_residue_lt_one y))
  map_mul' x y := g.residue_eq_of_valuation_sub_lt_one (x * y) _ (by
    have : ((x * y : g.vE.integer) : g.Eb) - algebraMap kk g.Eb (g.residue x * g.residue y) =
        ((x : g.Eb) - algebraMap kk g.Eb (g.residue x)) * (y : g.Eb) +
          algebraMap kk g.Eb (g.residue x) * ((y : g.Eb) - algebraMap kk g.Eb (g.residue y)) := by
      rw [map_mul]; push_cast; ring
    rw [this]
    refine g.vE.map_add_lt ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' y.2) (g.valuation_sub_residue_lt_one x)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (g.valuation_algebraMap_le_one _)) (g.valuation_sub_residue_lt_one y))

theorem ValuedGround.residueHom_surjective : Function.Surjective g.residueHom := fun c =>
  ⟨⟨algebraMap kk g.Eb c, g.valuation_algebraMap_le_one c⟩, g.residue_eq_of_valuation_sub_lt_one _ c (by simp)⟩

theorem ValuedGround.residueHom_eq_zero_iff (a : g.vE.integer) : g.residueHom a = 0 ↔ g.vE (a : g.Eb) < 1 := by
  constructor
  · intro h
    have := g.valuation_sub_residue_lt_one a
    rw [show g.residue a = 0 from h, map_zero, sub_zero] at this
    exact this
  · intro h
    exact g.residue_eq_of_valuation_sub_lt_one a 0 (by rw [map_zero, sub_zero]; exact h)

theorem existsJacobianParametersAtPrimeOverIntegers_valuedGround [IsAlgClosed kk] : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.ExistsJacobianParametersAtPrimeOverIntegers g.vE := by
  haveI : IsAlgClosed g.Eb := g.ground.1
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.existsJacobianParametersAtPrimeOverIntegers_of_perfect g.Eb kk g.residueHom g.residueHom_surjective g.residueHom_eq_zero_iff

end
end Desingularization.SemistableReduction.LevelSubrings

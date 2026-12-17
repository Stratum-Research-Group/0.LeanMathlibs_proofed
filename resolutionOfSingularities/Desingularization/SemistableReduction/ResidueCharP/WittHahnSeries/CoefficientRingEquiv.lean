import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PAdicHahnSeriesFieldSummary
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

attribute [ext] TeichmullerSeries.ext

variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]

noncomputable def unitBall (p : ℕ) [Fact p.Prime] (e : ℝ) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] [IsUltrametricDist (TeichmullerSeries p e κ)] :
    Subring (TeichmullerSeries p e κ) := (NormedField.valuation (K := TeichmullerSeries p e κ)).integer

theorem norm_le_one_of_mem_unitBall [IsUltrametricDist (TeichmullerSeries p e κ)] (x : unitBall p e κ) : ‖(x : TeichmullerSeries p e κ)‖ ≤ 1 := by
  have h : ‖(x : TeichmullerSeries p e κ)‖₊ ≤ 1 := x.2
  exact_mod_cast h

noncomputable def residueRingHom (h : ResidueCoeffZeroRingHom.{u}) (he : 0 < e) [IsUltrametricDist (TeichmullerSeries p e κ)] : unitBall p e κ →+* κ where
  toFun x := (x : TeichmullerSeries p e κ).coeff 0
  map_one' := (h p e he κ).2.2.1
  map_mul' x y := ((h p e he κ).1 x y (norm_le_one_of_mem_unitBall x) (norm_le_one_of_mem_unitBall y)).2
  map_zero' := ((h p e he κ).2.1 (0 : TeichmullerSeries p e κ) (by simp)).2 (by simp)
  map_add' x y := ((h p e he κ).1 x y (norm_le_one_of_mem_unitBall x) (norm_le_one_of_mem_unitBall y)).1

theorem unitBall_ringHom_apply_eq_coeff_zero (h : ResidueCoeffZeroRingHom.{u}) (he : 0 < e) [IsUltrametricDist (TeichmullerSeries p e κ)] (x : unitBall p e κ) :
    residueRingHom h he x = (x : TeichmullerSeries p e κ).coeff 0 := rfl

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

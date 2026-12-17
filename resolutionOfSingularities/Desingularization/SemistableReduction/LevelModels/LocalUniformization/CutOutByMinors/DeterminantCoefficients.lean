import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable

theorem coeff_det {σ : Type} {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq σ] (M : Matrix n n (MvPowerSeries σ R)) (d : σ →₀ ℕ) :
    coeff d M.det = ∑ l ∈ Finset.finsuppAntidiag Finset.univ d,
      (Matrix.of fun i j => coeff (l i) (M i j)).det := by
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  simp_rw [← Matrix.det_transpose (Matrix.of _), Matrix.det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Units.smul_def, map_zsmul, coeff_prod, Finset.smul_sum]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorProductIsStable

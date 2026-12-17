import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DerivationMatrixDeterminant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DerivationMatrix
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem chartsFullOfBallInvariantValuation : ChartsFullOfBallInvariantValuation vk := by
  intro K _ _ Ω _ _ _ _ η P L hP hL _ hB hg C
  obtain ⟨n, q, x, ε, r, hr, ⟨hq, -, ht, hT, hx⟩, hF⟩ := hB
  have hD := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.dualDerivationsExist hg
  have hcard := card_coordinateIndex_eq_of_trdeg_eq (equivImage P L hL) ht C
  let σ : Fin n ≃ C.CoordinateIndex := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  have hA := derivationMatrix_det_ne_zero hD hL hq hT hx C σ
  have hden : 0 < (Fintype.card (Equiv.Perm C.CoordinateIndex) : ℝ) * (1 / r) ^ Fintype.card C.CoordinateIndex :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (pow_pos (by positivity) _)
  have hM0 : 0 < ‖(derivationMatrix hL hq C σ).det‖ /
      ((Fintype.card (Equiv.Perm C.CoordinateIndex) : ℝ) * (1 / r) ^ Fintype.card C.CoordinateIndex) :=
    div_pos (norm_pos_iff.2 hA) hden
  refine lt_of_lt_of_le (Real.toNNReal_pos.2 hM0) (le_expNegEps_of_forall_le ?_ ?_)
  · obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
    exact ⟨C, J, ValuationChart.IsRefinedBy.refl C, hJ⟩
  · intro C' J _ hJ
    have hb := norm_derivationMatrix_det_le_mul_logJacobian hD hP hL hq hr hF C σ C' J hJ
    rw [Real.toNNReal_le_iff_le_coe]
    change _ ≤ ‖J‖
    rw [div_le_iff₀ hden]
    linarith

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

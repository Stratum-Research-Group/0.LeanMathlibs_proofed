import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.DerivativeMatrix
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.Charts.LogJacobian Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem fullOfInvariantBall : FullOfInvariantBall k := by
  intro K _ _ Ω _ _ _ _ η P L hP hL _ hB C
  obtain ⟨n, q, x, ε, r, hr, ⟨hq, -, ht, hT, hx⟩, hF⟩ := hB
  have hD := Desingularization.SemistableReduction.Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase (isTrivialOnBase_normValuation hP)
  have hcard := card_coordinateIndex_eq (equivImage P L hL) ht C
  let σ : Fin n ≃ C.CoordinateIndex := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  have hA := det_derivativeMatrix_ne_zero hD hL hq hT hx C σ
  have hden : 0 < (Fintype.card (Equiv.Perm C.CoordinateIndex) : ℝ) * (1 / r) ^ Fintype.card C.CoordinateIndex :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (pow_pos (by positivity) _)
  have hM0 : 0 < ‖(derivativeMatrix hL hq C σ).det‖ /
      ((Fintype.card (Equiv.Perm C.CoordinateIndex) : ℝ) * (1 / r) ^ Fintype.card C.CoordinateIndex) :=
    div_pos (norm_pos_iff.2 hA) hden
  refine lt_of_lt_of_le (Real.toNNReal_pos.2 hM0) (le_infLogJacobianValuation ?_ ?_)
  · obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
    exact ⟨C, J, MonomialChart.IsDominatedBy.refl C, hJ⟩
  · intro C' J _ hJ
    have hb := norm_det_derivativeMatrix_le hD hP hL hq hr hF C σ C' J hJ
    rw [Real.toNNReal_le_iff_le_coe]
    change _ ≤ ‖J‖
    rw [div_le_iff₀ hden]
    linarith

end Desingularization.SemistableReduction.CubeTranslations

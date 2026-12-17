import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TransportDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DerivationMatrix
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {n : ℕ} {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem norm_transportDerivation_mul_le_norm (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    {q : PowerSeriesHom vk K (Fin n)} (hq : IsDeformationMap q) {r : ℝ} (hF : IsInvariantUnderPolydisc η (fun _ => r) q) (a : Fin n) (z : L) :
    ‖transportDerivation (equivImage P L hL) (coeffDerivation q hq a) z‖ * r ≤ ‖(z : Ω)‖ := by
  have h := toFun_coeffDerivation_mul_le η hP.1 q hq hF a ((equivImage P L hL).symm z)
  have hz : (z : Ω) = P ((equivImage P L hL).symm z) := by
    rw [← coe_equivImage_apply P L hL, AlgEquiv.apply_symm_apply]
  rw [transportDerivation_apply, coe_equivImage_apply, hP.2.1, hz, hP.2.1]
  exact h

theorem transportDerivation_equivImage_apply_of_isTranslationBy (hL : IsImageField P L)
    {q : PowerSeriesHom vk K (Fin n)} (hq : IsDeformationMap q) {x : Fin n → K} {ε : Fin n → Bool} (hT : IsTranslationBy q x ε X 1)
    (a b : Fin n) : transportDerivation (equivImage P L hL) (coeffDerivation q hq a) (equivImage P L hL (x b)) =
      if a = b then (if ε b then P (x b) else 1) else 0 := by
  rw [transportDerivation_apply, AlgEquiv.symm_apply_apply, coeffDerivation_apply_of_isTranslationBy q hq x ε hT, coe_equivImage_apply]
  split_ifs <;> simp

theorem norm_transportDerivation_div_logScale_le (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) {q : PowerSeriesHom vk K (Fin n)} (hq : IsDeformationMap q) {r : ℝ}
    (hr : 0 < r) (hF : IsInvariantUnderPolydisc η (fun _ => r) q) (C' : ValuationChart (normValuation Ω) L) (a : Fin n) (j : C'.CoordinateIndex) :
    ‖transportDerivation (equivImage P L hL) (coeffDerivation q hq a) (coordInField C' j) / C'.logScale j‖ ≤ 1 / r := by
  have hb := norm_transportDerivation_mul_le_norm hP hL hq hF a (coordInField C' j)
  have hnu : C'.logScale j ≠ 0 := logScale_ne_zero C' j
  have ht : ‖C'.coord j‖ ≤ ‖C'.logScale j‖ := by
    rcases j with j | j
    · exact le_rfl
    · have h1 := C'.valuation_le_one (C'.coord_mem (Sum.inr j))
      have h2 : (‖C'.coord (Sum.inr j)‖₊ : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa [ValuationChart.logScale] using h2
  have he : ((coordInField C' j : L) : Ω) = C'.coord j := rfl
  rw [he] at hb
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 hnu) hr]
  linarith

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DerivationMatrix

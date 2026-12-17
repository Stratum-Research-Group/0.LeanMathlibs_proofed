import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientsInAdjoin
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsAndScaling

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra

universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_of_isNormal_of_hasCoeffsIn_integralClosure (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {g : K} (hτ : IsDeformationMap τ) (hR : IsNormal R)
    (hg0 : g ≠ 0) (h : HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R {g})) (τ g)) : ScalesByUnit R τ g := by
  refine ⟨C g⁻¹ * τ g, fun d => ?_, ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul]
    have hd := h d
    rw [(hIc.span (R := R) (I := {g})).2.1, hIc.princ hR] at hd
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd
    rw [← hr]
    have e : g⁻¹ * (r • g) = r := by
      change g⁻¹ * ((r : K) * g) = r
      field_simp
    rw [e]
    exact r.2
  · rw [map_mul, constantCoeff_C, hτ g, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsAndScaling

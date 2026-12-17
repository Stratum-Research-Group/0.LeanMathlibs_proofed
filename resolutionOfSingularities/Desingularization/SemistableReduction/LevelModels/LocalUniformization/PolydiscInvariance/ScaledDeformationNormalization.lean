import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DeformationMapOfPurelyTranscendental
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem scaledDeformationMapsCoeffsIntoNormalization_of_coeffSpanProperties (hS : CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hB : SpecLocalizationProperties vk) : ScaledDeformationMapsCoeffsIntoNormalization vk := by
  intro K K' _ _ _ _ σ _ s i v τ τ' R p h g E R' Z hV hR hτ hlev hp hp0 hh hh0 hk hsp hcoef hvs hEf hvE hE hR'pt hR'
    hR'Z hZn hZN hg hU
  classical
  set A := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) with hA
  have hNR' : GlobalPrincipalization.normalization A ≤ R' := by
    obtain ⟨P, -, rfl⟩ := hR'
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAN : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))
  have hAZ : A ≤ Z := hAN.trans (hNR'.trans hR'Z)
  have hRZ : ∀ f ∈ R, i f ∈ Z := fun f hf => hAZ (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hEZ : ∀ e ∈ E, e ∈ Z := fun e he => hAZ (Algebra.subset_adjoin (Or.inr he))
  have hτ' : IsDeformationMap τ' := ScaledDeformationMapsCoeffsIntoNormalization.isDeformationMap_of_isPurelyTranscendentalBy hPowerSeriesExtensionProperties hV hτ hcoef hvs
  have hvZ : ∀ b, ScalesByUnit (Z : Set K') τ' (v b) := fun b => ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_mono bot_le (hvs b)
  have hv0 : ∀ b, v b ≠ 0 := fun b => hV.1.ne_zero b
  have hmono : ∀ a ∈ monomials (CubeTowers.principalIdeal p) R, ScalesByUnit (Z : Set K') τ' (i a) := fun a ha =>
    ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_image_of_rescaleBy hcoef hRZ hg (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_rescaleBy_of_mem_monomials hK hτ hlev hR hp0 hk hsp ha)
  have hAT : A ≤ DirectionConclusionOfNotBallInvariant.MonomialDenominators.coeffsInSubalgebra Z τ' := by
    rw [hA, Algebra.adjoin_le_iff]
    rintro x (⟨f, hf, rfl⟩ | hx)
    · refine DirectionConclusionOfNotBallInvariant.MonomialDenominators.mem_iff_hasCoeffsIn.2 fun d => ?_
      rw [hcoef]
      refine Z.mul_mem (Z.pow_mem hg _) (hRZ _ ?_)
      have := hk f hf d
      simp only [rescaleBy, ScaledDeformationMapsCoeffsIntoNormalization.coeff_rescale_const] at this
      exact this
    · refine DirectionConclusionOfNotBallInvariant.MonomialDenominators.mem_iff_hasCoeffsIn.2 ?_
      obtain ⟨a, ha, b, hb, n, rfl⟩ := hE x hx
      apply ScaledDeformationMapsCoeffsIntoNormalization.hasCoeffsIn_of_mem_of_scalesByUnit (hEZ _ hx)
      rw [div_eq_mul_inv]
      exact ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_mul (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_mul (hmono a ha) (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_inv hS ((map_ne_zero i).2 hb.2.1) (hmono b hb)))
        (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_prod _ _ fun t _ => ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_zpow hS (hv0 t) (hvZ t) (n t))
  have hfr : IsFractionSubalgebra A := DirectionConclusionOfNotBallInvariant.RationalFunctionExtension.isFractionSubalgebra_of_isPurelyTranscendentalBy i v hV R (hB.pt hR).2.2.1 A
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun b => Algebra.subset_adjoin (Or.inr (hvE ⟨b, rfl⟩)))
  have hNormLeCoeffs : GlobalPrincipalization.normalization A ≤ DirectionConclusionOfNotBallInvariant.MonomialDenominators.coeffsInSubalgebra Z τ' := by
    rw [GlobalPrincipalization.normalization, Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨d, hd, hd0, hdx⟩ := ScaledDeformationMapsCoeffsIntoNormalization.exists_mul_pow_mem_of_isIntegral hfr hx
    refine DirectionConclusionOfNotBallInvariant.MonomialDenominators.mem_iff_hasCoeffsIn.2 (hK.cic (D := τ' d) (F := τ' x) hZn hZN ((map_ne_zero τ').2 hd0) fun n => ?_)
    rw [← map_pow, ← map_mul]
    exact hAT (hdx n)
  have hR'T : R' ≤ DirectionConclusionOfNotBallInvariant.MonomialDenominators.coeffsInSubalgebra Z τ' := DirectionConclusionOfNotBallInvariant.MonomialDenominators.le_of_mem_spec_of_inv_mem hB hR' hR'Z hNormLeCoeffs
    (fun f hf hu => DirectionConclusionOfNotBallInvariant.MonomialDenominators.inv_mem_of_isUnitIn_of_isDeformationMap hS hτ' hf hu)
  exact ⟨fun f hf => hR'T hf, ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_mul (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_image_of_rescaleBy hcoef hRZ hg hsp) (ScaledDeformationMapsCoeffsIntoNormalization.scalesByUnit_prod _ _ fun t _ => hvZ t)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupOverOneUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.OneUnitsWeightedSums
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupOverOneUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem supOverOneUnitsGeCoeffFraction (V : PerfectCompleteValuation p O) : SupOverOneUnitsGeCoeffFraction V := by
  intro J L c l hl r hr
  have := ExistsTiltPointOfChartTilt.isDomain V
  let w := SupremumOverUnits.valuationOfMulUltrametric (fractionNorm V) (NormFunctionTransfer.fractionNorm_mul V) (NormFunctionTransfer.fractionNorm_add_le_max V)
    (NormFunctionTransfer.fractionNorm_eq_zero_iff V)
  have hval : ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 → ∃ a : FractionRing O, w a = ρ := by
    intro ρ h0 h1
    obtain ⟨a, ha⟩ := V.exists_val ρ h0 h1.le
    exact ⟨algebraMap O _ a, show fractionNorm V _ = ρ by rw [NormFunctionTransfer.fractionNorm_algebraMap, ha]⟩
  exact SupremumOverUnits.exists_units_lt_sum_prod_zpow_mul w hval J L c l hl r hr

theorem supOverOneUnitsGeCoeffUntilt_of_untiltFieldIsValued (V : PerfectCompleteValuation p O) (hC : UntiltFieldIsValued V) (hU : UntiltNormIsValuation V) : SupOverOneUnitsGeCoeffUntilt V := by
  intro _ ξ hξ J L c l hl r hr
  obtain ⟨h1, hdom, hmul, hadd, hz, h6, -⟩ := hC ξ hξ
  have := hdom
  let w := SupremumOverUnits.valuationOfMulUltrametric (untiltFieldNorm V ξ) hmul hadd hz
  have hval : ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 → ∃ a : UntiltField V ξ, w a = ρ := by
    intro ρ h0 hρ
    obtain ⟨a, ha⟩ := V.exists_val ρ h0 hρ.le
    refine ⟨algebraMap (UntiltRing V ξ) _ (Ideal.Quotient.mk _ (WittVector.teichmuller p a)), ?_⟩
    show untiltFieldNorm V ξ _ = ρ
    rw [h6, h1, (hU ξ hξ).1 a, ha]
  exact SupremumOverUnits.exists_units_lt_sum_prod_zpow_mul w hval J L c l hl r hr

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

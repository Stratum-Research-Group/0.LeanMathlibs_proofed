import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UnitCoeffGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormLtOneIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionRationalRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ratRankResTrdegOfGaussExtension_of_isGround [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RatRankResTrdegOfGaussExtension k Ω (normValuation Ω) :=
  haveI : _root_.Desingularization.PerfectBaseField k := _root_.Desingularization.PerfectBaseField.of_perfectField k
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ratRankResTrdegOfGaussExtension_of_abhyankarInequality (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hw) (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hw))

theorem nonempty_henselizationSubalgebra_sup_adjoin [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω))
    (L : IntermediateField k Ω) (C' : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (hG : IsGaussTuple (normValuation Ω) L.val a 1) :
    Nonempty (HenselizationSubalgebra (normValuation Ω) (C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a))) := by
  obtain ⟨D, hD, -⟩ := ValuationAtlases.existsProductChartOfGaussTuple Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartExtendsTranscendentalResidue (ratRankResTrdegOfGaussExtension_of_isGround hw) Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.residueTranscendentalOrMinpoly
    L C' N a hG
  exact nonempty_henselizationSubalgebra (ValuationAtlases.chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)) D hD

variable {B : Subalgebra (groundValuationRing k (normValuation Ω)) Ω}

theorem zpow_mem_of_inv_mem (S : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) {y : Ω} (hy : y ∈ S) (hy' : y⁻¹ ∈ S) (n : ℤ) : y ^ n ∈ S := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hy n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hy' _

theorem inv_mem_of_norm_eq_one (H : HenselizationSubalgebra (normValuation Ω) B) {y : Ω} (hy : y ∈ H.S) (h1 : ‖y‖ = 1) : y⁻¹ ∈ H.S :=
  H.inv y hy (LocalHenselianPoints.normValuation_eq_one_iff.2 h1)

theorem apply_mul_inv_mem_of_isMonomial (H : HenselizationSubalgebra (normValuation Ω) B) (g : Ω ≃ₐ[k] Ω) (hgn : ∀ z, ‖g z‖ = ‖z‖)
    (hgS : ∀ z ∈ H.S, g z ∈ H.S) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (hCS : C'.R ≤ H.S)
    (hx : ∀ i, g (C'.x i) / C'.x i ∈ H.S) {z : Ω} (hz : C'.IsMonomial z) : g z * z⁻¹ ∈ H.S := by
  obtain ⟨γ, hγ, e, he, he1, α, rfl⟩ := hz
  have hq : ∀ i, (g (C'.x i) / C'.x i) ^ α i ∈ H.S := fun i => by
    refine zpow_mem_of_inv_mem _ (hx i) ?_ _
    by_cases h0 : C'.x i = 0
    · rw [h0, div_zero, inv_zero]; exact zero_mem _
    · refine inv_mem_of_norm_eq_one H (hx i) ?_
      rw [norm_div, hgn, div_self (norm_ne_zero_iff.2 h0)]
  have he' : ‖e‖ = 1 := by
    have := LocalHenselianPoints.normValuation_eq_one_iff.1 he1; exact this
  have hp : ∏ i, (g (C'.x i) / C'.x i) ^ α i = (∏ i, g (C'.x i) ^ α i) * (∏ i, C'.x i ^ α i)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_zpow, div_eq_mul_inv]
  have hid : g (algebraMap k Ω γ * e * ∏ i, C'.x i ^ α i) * (algebraMap k Ω γ * e * ∏ i, C'.x i ^ α i)⁻¹ =
      (g e * e⁻¹) * ∏ i, (g (C'.x i) / C'.x i) ^ α i := by
    have hγ' : algebraMap k Ω γ * (algebraMap k Ω γ)⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hγ)
    rw [map_mul, map_mul, map_prod, AlgEquiv.commutes]
    simp only [map_zpow₀]
    rw [hp, mul_inv, mul_inv]
    linear_combination (g e * (∏ i, g (C'.x i) ^ α i) * e⁻¹ * (∏ i, C'.x i ^ α i)⁻¹) * hγ'
  rw [hid]
  exact mul_mem (mul_mem (hgS _ (hCS he)) (inv_mem_of_norm_eq_one H (hCS he) he'))
    (prod_mem fun i _ => hq i)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra

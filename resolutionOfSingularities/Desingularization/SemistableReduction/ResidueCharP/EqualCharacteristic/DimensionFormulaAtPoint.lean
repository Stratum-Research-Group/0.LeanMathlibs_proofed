import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem dimensionFormulaPoint_of_dimensionFormulaVerticalPoint (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hD : DimensionFormulaFiniteType (k := k))
    (hV : DimensionFormulaVerticalPoint vk) : DimensionFormulaPoint vk := by
  intro K _ _ R _ n hR hn
  by_cases hv : ∃ c : k, c ≠ 0 ∧ algebraMap k K c ∈ nonunitsIn R
  · obtain ⟨h, d, W, h1, h2, h3⟩ := hV K R n hR hn hv
    refine ⟨h, d, W, h1, h2, fun hk => ?_, fun _ => h3⟩
    obtain ⟨c, hc0, hc⟩ := hv
    exact absurd ⟨hc.1, (_root_.map_ne_zero _).2 hc0, by rw [← map_inv₀]; exact hk _⟩ hc.2
  · have hk : ∀ c : k, algebraMap k K c ∈ R := by
      intro c
      by_cases hc0 : c = 0
      · rw [hc0, map_zero]; exact R.zero_mem
      rcases le_total (vk c) 1 with h1 | h1
      · exact R.algebraMap_mem (⟨c, h1⟩ : vk.integer)
      · have h2 : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
        have hx : algebraMap k K c⁻¹ ∈ R := R.algebraMap_mem (⟨c⁻¹, h2⟩ : vk.integer)
        have hU : IsUnitIn R (algebraMap k K c⁻¹) := by
          by_contra hU
          exact hv ⟨c⁻¹, inv_ne_zero hc0, hx, hU⟩
        have h3 := hU.2.2
        rwa [map_inv₀, inv_inv] at h3
    obtain ⟨h, d, W, h1, h2, h3⟩ := DimensionAtPoints.exists_residueTranscendenceBasis_of_isPoint hB hD R n hR hn hk
    exact ⟨h, d, W, h1, h2, fun _ => h3, fun hv' => absurd hv' hv⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart

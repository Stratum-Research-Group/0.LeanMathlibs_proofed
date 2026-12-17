import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTaylorMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem logChartTaylorExistsUnique_of_specLocalization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : LogChartTaylorExistsUnique vk := by
  intro K _ _ π A r c d e Q y W a₀ hL
  obtain ⟨hCh, hQ, ⟨hPA, hEt⟩, hLI, -⟩ := hL
  let _ : Algebra (monoidTermAlgebra (vk := vk) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale (monoidTermAlgebra (vk := vk) e Q y W) A := hEt
  have _ : IsFractionRing A K := TaylorMaps.isFractionRing_of_forall_eq_div A hCh.2.1
  have _ : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (M := nonZeroDivisors A)
  have _ : IsScalarTower (monoidTermAlgebra (vk := vk) e Q y W) A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.FormallyEtale (monoidTermAlgebra (vk := vk) e Q y W) K := Algebra.FormallyEtale.comp _ A K
  refine ⟨fun T => ?_, fun τ τ' h0 h0' he hy hW => TaylorMaps.algHom_ext_of_formallyEtale (vk := vk) (e := e) (Q := Q) (y := y) (W := W) τ τ' h0 h0' he hy hW⟩
  obtain ⟨τ, h0, hτ⟩ := TaylorMaps.exists_extension_taylorMapIntegralCoeff hQ hLI T
  exact ⟨τ, TaylorMaps.isTaylorMap_of_eq_taylorMapIntegralCoeff hQ hLI T τ h0 hτ,
    fun hT f hf => TaylorMaps.hasCoeffsIn_of_eq_taylorMapIntegralCoeff hQ hLI A hPA hEt T hT τ h0 hτ f hf⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart

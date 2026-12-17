import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapAtPoint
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

namespace TaylorAtPoint
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RescaledTaylorMaps

end TaylorAtPoint
open Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.TaylorAtPoint Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RescaledTaylorMaps in
theorem taylorMapExistsUnique_of_logChartTaylor (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk)
    (hT : LogChartTaylorExistsUnique vk) : TaylorMapExistsUnique vk := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  set m : K := algebraMap k K a₀ with hm
  have hmR : m ∈ R := R.algebraMap_mem (⟨a₀, (Valuation.mem_integer_iff _ _).2 hord.le⟩ : vk.integer)
  obtain ⟨f, hfA, hfU, hsub⟩ := hB.spread hRA (Set.finite_singleton m) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA'c, hA'spec⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ spec (away A f) := by rw [hA'spec]; exact ⟨hRA, hfU⟩
  let π' : IdealSheaf vk K := fun R' => span R' {m}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀Q, hord, radical_span R {m}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' (away A f) R hA'c hRA' ⟨{m}, Set.finite_singleton m, hsub, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA'c hsA hsU.2.1
  have hRB : R ∈ spec (away (away A f) s) := by rw [hBspec]; exact ⟨hRA', hsU⟩
  obtain ⟨hex, huniq⟩ := hT K π' (away (away A f) s) _ _ _ C.e C.monoid C.y C.W a₀' hLC
  obtain ⟨τ1, ⟨hτc, hτe, hτy, hτW⟩, hτB⟩ := hex 1
  have hloc := (hB.spec_iff.mp hRB).2
  refine ⟨fun T => ⟨rescaleTaylorMap T τ1, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro g; rw [rescaleTaylorMap_apply, constantCoeff_rescale, hτc]
  · intro i; rw [rescaleTaylorMap_apply, hτe]; simp [rescale_C, rescale_X]
  · intro i; rw [rescaleTaylorMap_apply, hτy]; simp [rescale_C, rescale_X]
  · intro i; rw [rescaleTaylorMap_apply, hτW]; simp [rescale_C, rescale_X]
  · intro hTR g hg
    obtain ⟨a, haB, b, hbB, hbU, rfl⟩ := hloc.2 g hg
    have hB1 : (1 : K) ∈ away (away A f) s := Subalgebra.one_mem _
    have ha := hτB hB1 a haB
    have hb := hτB hB1 b hbB
    have hcoef : HasCoeffsIn (R : Set K) (τ1 (a / b)) := by
      refine hasCoeffsIn_of_mul_eq R _ (τ1 b) (τ1 a) (fun d => hloc.1 (hb d)) (fun d => hloc.1 (ha d)) ?_ ?_
      · rw [hτc]; exact hbU
      · rw [← map_mul, div_mul_cancel₀ _ hbU.2.1]
    rw [rescaleTaylorMap_apply]
    exact hasCoeffsIn_rescale R T hTR _ hcoef
  · intro σ _ τ τ' h0 h0' he hy hW
    exact huniq τ τ' h0 h0' he hy hW

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart

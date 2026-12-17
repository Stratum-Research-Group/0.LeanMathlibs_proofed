import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoordinatesOfCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
namespace ExistsCommonCenterOfGaussExtensions
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)
end ExistsCommonCenterOfGaussExtensions

theorem existsDescendedRegularChart {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hR : SemistableChartLogCoordinates vk) (hKD : MapsCoeffsIntoDescends vk)
    (hChartFromBlowup : ChartFromBlowup vk) : ExistsDescendedRegularChart vk := by
  intro K _ _ η η₁ R ψ C₁ p hη hη₁ hRpt hηR hpR hp0 hkeep hsc hg hden hmon hpx hs1 hk1
  have hmem : ∀ y : K, y ∈ η.R := fun y => by
    rw [hη]
    exact Algebra.mem_top
  obtain ⟨A, hA, hRA⟩ := hRpt
  have hAR := ExistsCommonCenterOfGaussExtensions.le_of_mem_spec hRA
  have hfr : ∀ f ∈ η.R, ∃ b ∈ R, IsUnitIn η.R b ∧ f * b ∈ R := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 f
    refine ⟨b, hAR hb, ⟨hmem b, hb0, hmem _⟩, ?_⟩
    rw [div_mul_cancel₀ _ hb0]
    exact hAR ha
  obtain ⟨T, s, z, j, C', -, -, -, -, -, -, -, -, hz, hC1z, -, -, hden', ⟨hr, hxr⟩, hsat, hmono, hs'⟩ :=
    hChartFromBlowup η η₁ R [ψ] ψ C₁ p ⟨A, hA, hRA⟩ hηR ⟨hmem p, hp0, hmem _⟩ hfr (List.mem_singleton_self _)
      (fun q hq => by
        rw [List.mem_singleton.1 hq]
        exact ⟨hkeep, hsc, hk1⟩) hη₁ hg hden hpR hmon hpx hs1
  subst hz
  refine ⟨C', hden', hsat, hmono, fun τ hτ hk hc => ?_, hs'⟩
  exact MonomialColonSubalgebra.preservesCoordinates_of_mem_spec hB hR hKD C' C₁ R p τ hτ hden'.1 hC1z (hden'.1 hpR) hp0 hsat hmono hden' hr hxr
    (fun j => (Fin.cast hs' j).elim0) hk hc
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

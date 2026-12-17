import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousValuationCharacters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs

noncomputable section

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u

theorem exists_away_forall_hasLogCoordinates {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hGC : LogChartNearGoodPoint vk)
    (hCG : PointsOfLogChartGood vk) {π : IdealSheaf vk K} {A R : Subalgebra vk.integer K} (hA : IsAffineChart A)
    (hS : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) (hR : R ∈ spec A) (hg : HasLogCoordinates π R) :
    ∃ s ∈ A, IsUnitIn R s ∧ IsAffineChart (away A s) ∧ R ∈ spec (away A s) ∧
      ∀ R0 ∈ spec (away A s), R0 ∈ spec A ∧ HasLogCoordinates π R0 := by
  obtain ⟨C⟩ := hg
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K π A R hA hR hS C
  have hs0 : s ≠ 0 := hu.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hs0
  refine ⟨s, hs, hu, hc, ?_, fun R0 h0 => ⟨?_, ?_⟩⟩
  · rw [hsp]
    exact ⟨hR, hu⟩
  · rw [hsp] at h0
    exact h0.1
  · obtain ⟨C', -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0
    exact ⟨C'⟩

theorem isOpenSubspace_setOf_hasLogCoordinates {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hGC : LogChartNearGoodPoint vk)
    (hCG : PointsOfLogChartGood vk) (hMo : ModelProperties vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W) :
    IsOpenSubspace {R ∈ W | HasLogCoordinates (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨s, -, -, hc, hRs, hall⟩ := exists_away_forall_hasLogCoordinates hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ hRA hR.2
  exact ⟨away A s, hc, hRs, fun R0 h0 => ⟨hAW (hall R0 h0).1, (hall R0 h0).2⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus

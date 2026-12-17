import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundAndGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem RhoCharacterization.taylorMapsAreMutualSubstitutions (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hVT : CommutativeAlgebra.ValuativeTest vk)
    (hGC : CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCG : CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hRp : CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk) :
    RhoCharacterization.TaylorMapsAreMutualSubstitutions vk := by
  intro A t y₀ y₁ C₀ τ₀ hSt hy₀ _hy₁ hsp hmv hT
  have hmod : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety t) := hM.isModel_normalizedBlowup (hM.self A.F).1 hSt.1
  obtain ⟨hvar, -, -, hπQ, -⟩ := hM.var hmod
  obtain ⟨B, hBc, hy₀B, hBN⟩ := hV.pt hvar hy₀
  obtain ⟨S, hSf, hSsubB, -, hSgen⟩ := hπQ.1 B hBc hBN
  obtain ⟨s, hsB, hsU, a₀, hLC⟩ := hGC A.K A.boundaryIdeal B y₀ hBc hy₀B ⟨S, hSf, hSsubB, hSgen⟩ C₀
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hAspec⟩ := hB.away_chart hBc hsB hs0
  have hy₀A : y₀ ∈ spec (away B s) := by rw [hAspec]; exact ⟨hy₀B, hsU⟩
  have hy₁A : y₁ ∈ spec (away B s) := hB.trans hy₀A hsp
  have hpt₁ : CommutativeAlgebra.IsPoint y₁ := ⟨_, hAc, hy₁A⟩
  obtain ⟨C₁, -, -, -, -, -, -, -, hTay⟩ :=
    hCG A.K A.boundaryIdeal (away B s) C₀.r C₀.c C₀.d C₀.e C₀.monoid C₀.y C₀.W a₀ hLC y₁ hy₁A
  obtain ⟨τ₁, hτ₁c, hτ₁T, hτ₁keep⟩ := (hTP A.K A.boundaryIdeal y₁ hpt₁ C₁).1 1
  have hD₀ : LogCharts.IsTaylorMap (k := k) C₀.e C₀.y C₀.W 1 τ₀ := ⟨hmv, hT.1, hT.2.1, hT.2.2⟩
  have hD₁ : LogCharts.IsTaylorMap (k := k) C₁.e C₁.y C₁.W 1 τ₁ := ⟨hτ₁c, hτ₁T.1, hτ₁T.2.1, hτ₁T.2.2⟩
  obtain ⟨cc, hcc, hsub⟩ := hTay τ₀ τ₁ hD₀ hD₁
  obtain ⟨w, -, hw⟩ := hVT.ex hpt₁
  obtain ⟨cc', hcc', hinv⟩ :=
    (hRp A.K y₁ w hw cc 0 hcc.1 (fun d => by simp)).2.2 hcc
  refine ⟨C₁, τ₁, cc, cc', hτ₁c, hτ₁T, hcc.1, hcc'.1, hsub, fun f hf => ?_⟩
  rw [hsub]
  exact (hinv _ (hτ₁keep y₁.one_mem f hf)).symm

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

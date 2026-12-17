import Desingularization.SemistableReduction.PolydiscInvariance.TaylorSubstitutionAtGeneralization
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.GaussPointHypotheses
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace RhoCriteria
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.taylorMapsSubstituteAtGeneralization_of_chart_hypotheses (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hVT : BirationalAlgebra.ValuativeCriterion k)
    (hGC : BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hCG : BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k) (hRp : BirationalAlgebra.LogCharts.ReparametrizationGaussNorm k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization k := by
  intro A t y₀ y₁ C₀ τ₀ hSt hy₀ _hy₁ hsp hmv hT
  have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space t) := hM.isModel_blowup (hM.self A.F).1 hSt.1
  obtain ⟨hvar, -, -, hπQ, -⟩ := hM.var hmod
  obtain ⟨B, hBc, hy₀B, hBN⟩ := hV.pt hvar hy₀
  obtain ⟨S, hSf, hSB, -, hSgen⟩ := hπQ.1 B hBc hBN
  obtain ⟨s, hsB, hsU, a₀, hLC⟩ := hGC A.K A.uniformizerIdeal B y₀ hBc hy₀B ⟨S, hSf, hSB, hSgen⟩ C₀
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hAc, hAspec⟩ := hB.away_chart hBc hsB hs0
  have hy₀A : y₀ ∈ Desingularization.LogRegularModels.spec (away B s) := by rw [hAspec]; exact ⟨hy₀B, hsU⟩
  have hy₁A : y₁ ∈ Desingularization.LogRegularModels.spec (away B s) := hB.trans hy₀A hsp
  have hpt₁ : BirationalAlgebra.IsPoint y₁ := ⟨_, hAc, hy₁A⟩
  obtain ⟨C₁, -, -, -, -, -, hTay⟩ :=
    hCG A.K A.uniformizerIdeal (away B s) C₀.r C₀.c C₀.d C₀.e C₀.Q C₀.y C₀.W a₀ hLC y₁ hy₁A
  obtain ⟨τ₁, hτ₁c, hτ₁T, hτ₁keep⟩ := (hTP A.K A.uniformizerIdeal y₁ hpt₁ C₁).1 1
  have hD₀ : LogCharts.IsTaylorMap (k := k) C₀.e C₀.y C₀.W 1 τ₀ := ⟨hmv, hT.1, hT.2.1, hT.2.2⟩
  have hD₁ : LogCharts.IsTaylorMap (k := k) C₁.e C₁.y C₁.W 1 τ₁ := ⟨hτ₁c, hτ₁T.1, hτ₁T.2.1, hτ₁T.2.2⟩
  obtain ⟨cc, hcc, hsub⟩ := hTay τ₀ τ₁ hD₀ hD₁
  obtain ⟨w, -, hw⟩ := hVT.ex hpt₁
  obtain ⟨cc', hcc', hinv⟩ :=
    (hRp A.K y₁ w hw cc 0 hcc.1 (fun d => by simp)).2.2 hcc
  refine ⟨C₁, τ₁, cc, cc', hτ₁c, hτ₁T, hcc.1, hcc'.1, hsub, fun f hf => ?_⟩
  rw [hsub]
  exact (hinv _ (hτ₁keep y₁.one_mem f hf)).symm
end RhoCriteria

end Desingularization.SemistableReduction.CubeTranslations

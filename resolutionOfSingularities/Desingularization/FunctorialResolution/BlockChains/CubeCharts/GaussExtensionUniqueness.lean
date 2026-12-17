import Desingularization.SemistableReduction.CubeCharts.GaussExtensionUniqueness
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.isPureTranscendentalExtension_of_isCube {N : ι → ℕ} (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ N) : IsPureTranscendentalExtension ic μ := ⟨h.indep, h.gen⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isGaussExtension_unique (hG : GaussExtensionProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ N)
    (hη : η ∈ A₀.F.tube A₀.space) :
    ∃ ζ : (ι → ℝ) → Ac.Point, ∀ c : ι → ℝ, (∀ a, 0 < c a) → IsGaussExtension ic μ c η (ζ c) ∧
      ∀ ζ', IsGaussExtension ic μ c η ζ' → ζ' = ζ c := by
  have hfr : SpansFractionField η.R := spansFractionField_of_mem_isNormalVariety hV hB A₀.F.var hη.1
  have ex := fun (c : ι → ℝ) (h : ∀ a, 0 < c a) => hG.ex ic μ c η (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.isPureTranscendentalExtension_of_isCube hc) hfr h
  classical
  refine ⟨fun c => if h : ∀ a, 0 < c a then (ex c h).exists.choose
    else (ex (fun _ => 1) (fun _ => one_pos)).exists.choose, fun c hpos => ?_⟩
  simp only [dif_pos hpos]
  exact ⟨(ex c hpos).exists.choose_spec,
    fun ζ' h' => (ex c hpos).unique h' (ex c hpos).exists.choose_spec⟩

end
end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists

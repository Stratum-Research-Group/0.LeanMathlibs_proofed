import Desingularization.SemistableReduction.CubeCharts.GaussPointsOfCube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeChartProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.cellRadius_mem_Ioo (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) (γ : X.Γ) (b : ι) :
    Real.exp (-1) < X.r γ b ∧ X.r γ b < 1 :=
  hin.rng _ (X.cell γ).1 b

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.idealNorm_uniformizerIdeal_eq_exp_neg_one (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hin.mem.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussPoint_and_idealNorm_eq_exp_neg_one_of_isCube (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    η₁ ∈ A₁.F.tube A₁.space ∧ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ = Real.exp (-1) := by
  have hr : ∀ a : X.Γ × ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) a ≤ X.r a.1 a.2 ∧ X.r a.1 a.2 ≤ 1 := by
    intro a
    have := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.cellRadius_mem_Ioo hin X a.1 a.2
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.idealNorm_uniformizerIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2 η η₁ _ hin.mem.1 hr hg
  refine ⟨ht, hG hin.isG, ?_⟩
  obtain ⟨w, -, hw, hn, -⟩ := (hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2.2.2.2.2.2.1 η₁ ht
  rw [hn, isRestriction_unique hw hg.1, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.idealNorm_uniformizerIdeal_eq_exp_neg_one hin]
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart

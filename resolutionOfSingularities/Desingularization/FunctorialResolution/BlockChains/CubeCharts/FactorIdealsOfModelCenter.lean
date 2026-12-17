import Desingularization.SemistableReduction.CubeCharts.FactorIdealsOfModelCenter
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.StableHomogeneousIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {Q : Set (ι → ℝ)}

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdealAt (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (γ : X.Γ) :
    Desingularization.LogRegularModels.IdealSheaf k A₁.K := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ (fun b => v (γ, b)) X.S X.J

noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K)
    (v : X.Γ × ι → A₁.K) : List (Desingularization.LogRegularModels.IdealSheaf k A₁.K) :=
  pullAlong i₁ A₀.space J₀ :: ((X.S.toList.map fun d => pullAlong i₁ A₀.space (X.J d)) ++
    (Finset.univ.toList.map fun γ => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdealAt X i₁ v γ))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_of_mem_factorIdealList (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) : ∀ I ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList X J₀ i₁ v, A₁.IsStable I := by
  have hCF := hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube
  intro I hI
  simp only [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hI
  rcases hI with rfl | ⟨d, -, rfl⟩ | ⟨γ, -, rfl⟩
  · exact hCF.2.2.2.1 _ hin.stJ
  · exact hCF.2.2.2.1 _ (X.J_st d)
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_homogeneousIdeal hFL hC hcube (fun b => v (γ, b)) (fun b => ⟨(γ, b), rfl⟩) X.S X.S_ne X.J X.J_st

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_isModelCenter_isPrincipalAt_factors (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K}
    (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    ∃ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K), A₁.IsStable s ∧ IsCenterOnNormalizedBlowup A₁.F s η₁ R ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space (X.J d))) R) ∧
      ∀ γ, IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdealAt X i₁ v γ)) R := by
  have hst := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_of_mem_factorIdealList hFL hC hin X hcube
  have hs := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_listProdIdeal hC A₁ _ hst
  have ht := (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussPoint_and_idealNorm_eq_exp_neg_one_of_isCube hFL hGC hin X hcube hg).1
  obtain ⟨R, hR, -⟩ := hC.cn.ex (F := A₁.F) hs.1 ht
  have hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (listProdIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList X J₀ i₁ v))) R :=
    (hL.normalizedBlowupChartDescription.var A₁.F.var hs.1.1).2.2.1 R hR.1
  have hall := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPrincipalAt_of_listProdIdeal hC A₁ hs.1 hR.1 _ hst hp
  refine ⟨_, R, hs, hR, hall _ (by simp [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList]), fun d hd => hall _ ?_, fun γ => hall _ ?_⟩
  · simp only [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
  · simp only [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.factorIdealList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr ⟨γ, Finset.mem_univ _, rfl⟩)
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart

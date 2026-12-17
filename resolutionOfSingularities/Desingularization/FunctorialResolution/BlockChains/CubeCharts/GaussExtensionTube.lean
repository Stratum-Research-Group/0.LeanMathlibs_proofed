import Desingularization.SemistableReduction.CubeCharts.GaussExtensionTube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ChartDataOfModelCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussExtension_mem_tube_and_isGaussPoint (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point}
    (hζ : IsGaussExtension ic μ r η ζ) : ζ ∈ Ac.F.tube Ac.space ∧ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint Ac ζ := by
  have hbounds : ∀ b : ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) b ≤ r b ∧ r b ≤ 1 := by
    intro b
    have hb := hin.rng r hr b
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.idealNorm_uniformizerIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨hb.1.le, hb.2.le⟩
  obtain ⟨htube, hGauss, -⟩ :=
    (hGC A₀ Ac ic ι μ (fun _ => 1) hin.cube).2 η ζ _ hin.mem.1 hbounds hζ
  exact ⟨htube, hGauss hin.isG⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.not_isUnitIn_T_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hUM : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBallOfUnitRadius k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k)
    (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) (hns : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ)
    {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point} (hζ : IsGaussExtension ic μ r η ζ)
    {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {κ : Type} [Fintype κ] {i₁ : A₀.K →ₐ[k] A₁.K} {v : κ → A₁.K} {N : κ → ℕ}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v N) {η₁ : A₁.Point} (hr₁ : IsRestriction i₁ η₁ η) {R : Subalgebra k A₁.K}
    (hcR : η₁.HasCenter R) {m' : PresentationFamily A₁.F.X} (hm' : m' ∈ A₁.c.M) {q : LocalPresentation k A₁.K} (hq : q ∈ m'.presentationsAt R) :
    ¬ Desingularization.LogRegularModels.IsUnitIn R q.T := by
  intro hu
  obtain ⟨i', rfl, R₀', hR₀', hdR⟩ := hq
  have hR₀'X : R₀' ∈ A₁.space := (m'.chart i').2.1 hR₀'
  have hc₀' : η₁.HasCenter R₀' := hasCenter_of_dominates hcR hdR
  obtain ⟨m, hm, hlift⟩ := exists_mem_of_forall₂_right hcube.lifts hm'
  obtain ⟨p, hp, hind⟩ := (hlift R₀' hR₀'X).1 _ ⟨i', rfl, R₀', hR₀', dominates_refl _⟩
  have hT : (m'.p i').T = i₁ p.T := T_eq_apply_T_of_ind hind
  have hv1 : η.v p.T = 1 := by
    rw [hr₁.2, ← hT]
    exact toFun_eq_one_of_isUnitIn hcR hu
  obtain ⟨i₀, rfl, S₀, hS₀, hdS₀⟩ := hp
  have hS₀X : S₀ ∈ A₀.space := (m.chart i₀).2.1 hS₀
  have hcS₀ : η.HasCenter S₀ := hasCenter_of_dominates (hasCenter_comap_of_isRestriction i₁ hr₁ hc₀') hdS₀
  obtain ⟨hζt, hζG⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussExtension_mem_tube_and_isGaussPoint hGC hin hr hζ
  obtain ⟨Rc, hRc, -⟩ := hC.cn.ex (F := Ac.F) hin.stΞ.1 hζt
  obtain ⟨Rc₀, hRc₀, hdc⟩ := exists_dominated_of_mem_normalizedBlowup hRc.1
  have hcc₀ : ζ.HasCenter Rc₀ := hasCenter_of_dominates hRc.2 hdc
  obtain ⟨R₃, hR₃, -, hd₃, hc₃, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_lies_over_of_isCube hL hQ hin.cube hζ.1 hRc₀ hcc₀
  have e := hL.valuation_point.cen_uniq A₀.F.var hR₃ hS₀X hc₃ hcS₀
  subst e
  obtain ⟨m'', hm'', hlift'⟩ := exists_mem_of_forall₂_left hin.cube.lifts hm
  obtain ⟨p'', hp'', hind''⟩ := (hlift' Rc₀ hRc₀).2 _ ⟨i₀, rfl, R₃, hS₀, hd₃⟩
  have hT'' : p''.T = ic (m.p i₀).T := T_eq_apply_T_of_ind hind''
  obtain ⟨i'', rfl, R'', hR'', hd''⟩ := hp''
  have hp''c : m''.p i'' ∈ m''.presentationsAt Rc := ⟨i'', rfl, R'', hR'', dominates_trans hdc hd''⟩
  have hTc : (m''.p i'').T ∈ Rc := T_mem_of_mem_at m'' hp''c
  have hv : ζ.v (m''.p i'').T = 1 := by
    rw [hT'', ← hζ.1.2]
    exact hv1
  exact hns r hr ζ hζ
    (hUM Ac Ξ ζ Rc hin.stΞ hζG hRc ⟨m'', hm'', _, hp''c, isUnitIn_of_toFun_eq_one hRc.2 hTc hv⟩)
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart

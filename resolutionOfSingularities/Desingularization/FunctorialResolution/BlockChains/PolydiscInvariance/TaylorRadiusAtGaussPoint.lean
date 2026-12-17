import Desingularization.SemistableReduction.PolydiscInvariance.TaylorRadiusAtGaussPoint
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.BallSupremumComparison
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.RelationIffMonomialBound : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    (A.HasTaylorRadiusFormula t W z ↔ ∃ x y, IsCenterOnNormalizedBlowup A.F W z x ∧ IsCenterOnNormalizedBlowup A.F t z y ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates x y ∧
      ∃ m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))

variable {k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.hasTaylorRadiusFormula_of_isGaussPoint (hiff : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.RelationIffMonomialBound k) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hTS : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization k)
    (hCB : SeriesCommuteSwapsWeightedBound k) (hGE : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointExists k) (hGT : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointMemTube k) (hCond : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall k) (hWeightedBoundProperties : WeightedBoundProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z ζ : A.Point) (ht : A.IsStable t) (hW : A.IsStable W) (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ)
    (hR : A.HasTaylorRadiusFormula t W ζ) : A.HasTaylorRadiusFormula t W z := by
  have hζ := hGT A z ζ hz hg
  obtain ⟨ξ, y₁, hCξ, hCy₁, hGξ, hGy₁, hDξ, m₁, hm₁, m₂, hm₂, N, hN, H⟩ := (hiff A t W ζ ht.1 hW.1 hζ).1 hR
  obtain ⟨hX, hMX, hoX, hMW, hVW, -, -, -, htubeW, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A hW
  obtain ⟨-, -, -, hMt, -, -, -, -, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A ht
  obtain ⟨x₀, ⟨hx₀, hzx₀⟩, -⟩ := hL.model.centre hMW hz
  obtain ⟨y₀, ⟨hy₀, hzy₀⟩, -⟩ := hL.model.centre hMt hz
  have dW := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.descend_of_isGauss hL hF A hW hz hg ⟨hx₀, hzx₀⟩ hCξ
  have dt := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.descend_of_isGauss hL hF A ht hz hg ⟨hy₀, hzy₀⟩ hCy₁
  have hGx : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x₀ := dW.1 hGξ
  have hGy : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y₀ := dt.1 hGy₁
  have hPξ : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space t) ξ := (hC.cn.dom ht.1 hW.1 hζ hCy₁ hCξ).1 hDξ
  have hD : Desingularization.LogRegularModels.Dominates x₀ y₀ :=
    (hC.cn.dom ht.1 hW.1 hz ⟨hy₀, hzy₀⟩ ⟨hx₀, hzx₀⟩).2 (dW.2.2.1 t ht hPξ)
  obtain ⟨m₁', hm₁', hu₁⟩ := dW.2.1 m₁ hm₁
  obtain ⟨m₂', hm₂', hu₂⟩ := dW.2.1 m₂ hm₂
  have hxξ : x₀ ≤ ξ := (hL.base.spec_iff.1 dW.2.2.2).2.1
  obtain ⟨C₀⟩ := hGy
  obtain ⟨l, hl, hkp, -, -, hsc, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_wordAt hL hF A hW hx₀
  have hInvW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hg2 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv z hz ζ hg W hInvW hW.1.2.2 x₀ hx₀ ξ hCξ.1 hzx₀ hCξ.2 l hl
  have hsb := (hL.resolutionHypotheses_of_logRegularChartProperties.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  refine (hiff A t W z ht.1 hW.1 hz).2 ⟨x₀, y₀, ⟨hx₀, hzx₀⟩, ⟨hy₀, hzy₀⟩, dW.1 hGξ, ⟨C₀⟩, hD, m₁', hm₁', m₂', hm₂',
    N, hN, fun w hw => ?_⟩
  obtain ⟨R, hRx, hwR⟩ := hw.2.2
  rw [Set.mem_singleton_iff] at hRx
  subst hRx
  have hwX : w ∈ A.F.tube A.space := by rw [← htubeW]; exact ⟨hw.1, hw.2.1, R, hx₀, hwR⟩
  obtain ⟨u, hgu⟩ := hGE A w hwX
  have hu := hGT A w u hwX hgu
  obtain ⟨x₁, ⟨hx₁, hux₁⟩, -⟩ := hL.model.centre hMW hu
  have hg1 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hwX u hgu W hInvW hW.1.2.2 R hx₀ x₁ hx₁ hwR hux₁ l hl
  have hx₁ξ : x₁ = ξ := eq_of_gen hL.base hg1.2 hg2.2
  subst hx₁ξ
  have hut : u ∈ A.F.tube {x₁} := ⟨hu.1, hu.2.1, x₁, rfl, hux₁⟩
  obtain ⟨Hle, Hiff⟩ := H u hut
  have hval : ∀ m' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, u.v m' = w.v m' := by
    intro m' hm'
    rw [hg1.1 m' hm'.1]
    exact hF.gauss.scales (hF.gauss.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR) hm'.1
      (hF.seriesExpansion_exists.word_scales l hkp (fun p hp => hsc p hp m' hm'))
  have hval2 : ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x₁, ∀ m' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, Desingularization.LogRegularModels.IsUnitIn x₁ (m / m') → u.v m = w.v m' := by
    intro m hm m' hm' hU
    have e : m = m / m' * m' := by field_simp [hm'.2.1]
    rw [e, u.mul _ (hux₁.1 hU.1) _ (hux₁.1 (hxξ hm'.1)), toFun_eq_one_of_isUnitIn hux₁ hU, one_mul, hval m' hm']
  have e₁ := hval2 m₁ hm₁ m₁' hm₁' hu₁
  have e₂ := hval2 m₂ hm₂ m₂' hm₂' hu₂
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hwX u hgu
  have hwy : IsCenterOnNormalizedBlowup A.F t w y₀ := ⟨hy₀, hasCenter_of_dominates hwR hD⟩
  refine ⟨by rw [← e₁, ← e₂]; exact Hle, fun r hr0 hr1 => ?_⟩
  rw [← e₁, ← e₂, ← Hiff r hr0 hr1]
  exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.ballSup_le_idealNorm_of_le_gaussPoint hL hF hC hTS hCB hCond hWeightedBoundProperties A ht hW hwX hgu hu ⟨hx₀, hwR⟩ hwy hD C₀ hr0 hr1,
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.ballSup_le_idealNorm_gaussPoint_of_le hL hF hC hTS hWeightedBoundProperties A ht hW hwX hgu hu hwy C₀ hr0 hr1⟩

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria

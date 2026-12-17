import Desingularization.SemistableReduction.CubeCharts.CellDecomposition
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CellDecompositionProperties
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.LogRefinementBallSup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace CellDecompositionExists
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.cellDecompositionExists_of_homogeneousChart_finiteNet (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hWeightedBoundProperties : WeightedBoundProperties k) (hGE : GaussExtensionProperties k)
    (hGaussNormsContCentersFinite : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hSR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableSncRefinement k) (hDE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k)
    (hHom : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.ExistsHomogeneousSncChart k) (hCov : FiniteNetBoundedRatios.{u}) (hWit : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.ExistsCoordinateDeformationNotFixing k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin hns
  have cube := hin.cube
  have hηL := hin.mem
  have hηt : η ∈ A₀.F.tube A₀.space := hηL.1
  have hnmη : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hηL.2
  obtain ⟨ζ, hζ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isGaussExtension_unique hGE hL.var hL.base cube hηt
  have hQpos : ∀ r ∈ Q, ∀ b, 0 < r b := fun r hr b => (Real.exp_pos _).trans (hin.rng r hr b).1
  have hGQ : ∀ r ∈ Q, IsGaussExtension ic μ r η (ζ r) := fun r hr => (hζ r (hQpos r hr)).1
  have huniq : ∀ r ∈ Q, ∀ ζ', IsGaussExtension ic μ r η ζ' → ζ' = ζ r := fun r hr => (hζ r (hQpos r hr)).2
  have NC := hGaussNormsContCentersFinite A₀ Ac ic ι μ (fun _ => 1) cube η hηt ζ
  have hGS : ∀ c ∈ {c : ι → ℝ | ∀ a, A₀.idealNorm A₀.F.π η ^ (fun _ : ι => (1 : ℕ)) a ≤ c a ∧ c a ≤ 1},
      IsGaussExtension ic μ c η (ζ c) := by
    intro c hc
    refine (hζ c fun a => ?_).1
    have h1 := (hc a).1
    simp only [hnmη, pow_one] at h1
    exact (Real.exp_pos _).trans_le h1
  obtain ⟨hcont, hfin⟩ := NC hGS
  have hQS : Q ⊆ {c : ι → ℝ | ∀ a, A₀.idealNorm A₀.F.π η ^ (fun _ : ι => (1 : ℕ)) a ≤ c a ∧ c a ≤ 1} := by
    intro r hr a
    simp only [hnmη, pow_one]
    exact ⟨(hin.rng r hr a).1.le, (hin.rng r hr a).2.le⟩
  have hGC2 := (hGC A₀ Ac ic ι μ (fun _ => 1) cube).2
  have hIsG : ∀ r ∈ Q, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint Ac (ζ r) := fun r hr => (hGC2 η (ζ r) r hηt (hQS hr) (hGQ r hr)).2.1 hin.isG
  have hgd : ∀ r ∈ Q, IsLogRegularAtCenterOnBlowup Ac.F Ξ (ζ r) := fun r hr => hin.good r hr (ζ r) (hGQ r hr)
  have hns' : ∀ r ∈ Q, ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ (ζ r) := fun r hr => hns r hr (ζ r) (hGQ r hr)
  obtain ⟨m, hm0, hm1, hmJ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_uniform_idealNorm_lt_ballSup hC hL.var hL.normalizedBlowupChartDescription hL.taylorPt hL.valuation_point hL.base hWeightedBoundProperties hFC.chainProperties hFC.seriesExpansion_exists
    hFC.stability hDE hin.stΞ hin.cpt hQS ζ hcont hgd hIsG hns'
  obtain ⟨Ξ₁, hS1, hLR, hΞ₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isLogRefinement_ballSup_eq hSR hC hL.normalizedBlowupChartDescription hL.valuation_point Ac hin.stΞ
  have hR1 : ∀ r ∈ Q, IsLogRegularAtCenterOnBlowup Ac.F Ξ₁ (ζ r) ∧ (∀ x, IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ r) x → Desingularization.LogRegularModels.IsRegularWithNormalCrossings Ac.uniformizerIdeal x) ∧
      ∀ J, Ac.F.IsAdmissibleIdeal Ac.space J → ∀ t, 0 ≤ t → t ≤ 1 → ballSup Ac.F Ξ₁ J t (ζ r) = ballSup Ac.F Ξ J t (ζ r) :=
    fun r hr => hΞ₁ (ζ r) (hIsG r hr).1 (hgd r hr)
  classical
  let cen : (ι → ℝ) → Subalgebra k Ac.K := fun r =>
    if h : ∃ x, IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ r) x then h.choose else ⊥
  have hcen : ∀ r ∈ Q, IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ r) (cen r) := by
    intro r hr
    have h : ∃ x, IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ r) x := (hC.cn.ex hS1.1 (hIsG r hr).1).exists
    simp only [cen, dif_pos h]
    exact h.choose_spec
  have hfinC : (cen '' Q).Finite := (hfin Ξ₁ hS1.1).subset (by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hQS hr, hcen r hr⟩)
  have htm : ∀ x ∈ cen '' Q, ∃ (r : ι → ℝ) (_ : r ∈ Q) (C : LogCoordinateSystem (ζ r)) (e : C.CoordinateIndex → ι → ℤ), cen r = x ∧
      C.R = x ∧ Desingularization.LogRegularModels.radical C.R (Ac.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b) ∧
      ∀ l, if C.isMonomialIndex l then e l = 0 else ∃ g, C.coord l = ic g * ∏ b, μ b ^ e l b := by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨C, hCR, hrad, hhom⟩ := hHom A₀ Ac ι ic μ Ξ₁ (ζ r) (cen r) cube hS1 (hIsG r hr) (hcen r hr)
      ((hR1 r hr).2.1 _ (hcen r hr))
    choose g n hgn using hhom
    refine ⟨r, hr, C, fun l => if C.isMonomialIndex l then 0 else n l, rfl, hCR, hrad, fun a => ⟨g a, n a, hgn a⟩,
      fun l => ?_⟩
    by_cases h : C.isMonomialIndex l = true
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact ⟨g l, hgn l⟩
  choose rep hrep C0 e0 hspec using htm
  let E : Subalgebra k Ac.K → Finset (ι → ℤ) := fun x =>
    if hx : x ∈ cen '' Q then Finset.univ.image (e0 x hx) else ∅
  obtain ⟨D, hD1, hmD⟩ : ∃ D : ℝ, 1 < D ∧ m * D ^ 3 < 1 := by
    set s := (1 - m) / 8 with hs
    refine ⟨1 + s, by linarith, ?_⟩
    have hs0 : 0 < s := by linarith
    have hs1 : s ≤ 1 / 8 := by linarith
    have h2 : s * s ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left hs1 hs0.le
    have h3 : s * s * s ≤ s * s * (1 / 8) := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hs0.le hs0.le)
    have h1 : (1 + s) ^ 3 ≤ 1 + 4 * s := by
      have e : (1 + s) ^ 3 = 1 + 3 * s + 3 * (s * s) + s * s * s := by ring
      rw [e]
      linarith
    calc m * (1 + s) ^ 3 ≤ m * (1 + 4 * s) := mul_le_mul_of_nonneg_left h1 hm0.le
      _ < 1 := by
        have h4 : 0 < (1 - m) * (1 - m / 2) := mul_pos (by linarith) (by linarith)
        rw [hs]
        nlinarith
  obtain ⟨T, hTQ, hTcov⟩ := hCov ι Q (Subalgebra k Ac.K) cen E D hin.cpt hQpos hD1 hfinC
  have hmem : ∀ γ : ↥T, cen γ.1 ∈ cen '' Q := fun γ => ⟨γ.1, hTQ γ.2, rfl⟩
  have hcenC : ∀ γ : ↥T, (ζ γ.1).HasCenter (C0 (cen γ.1) (hmem γ)).R := fun γ => by
    rw [(hspec _ (hmem γ)).2.1]
    exact (hcen γ.1 (hTQ γ.2)).2
  refine ⟨Ξ₁, ↥T, inferInstance, fun γ => γ.1, fun γ => ζ γ.1,
    fun γ => RegularCell.ofHasCenter (C0 (cen γ.1) (hmem γ)) (hcenC γ), fun γ => e0 (cen γ.1) (hmem γ), D, m, hS1, hLR,
    hD1.le, hm0, hmD, fun γ => ?_, ?_⟩
  · have hγQ : γ.1 ∈ Q := hTQ γ.2
    obtain ⟨-, hCR, hrad, hhom, hexp⟩ := hspec _ (hmem γ)
    obtain ⟨J, hJ, hlt⟩ := hmJ γ.1 hγQ
    have hCn : IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ γ.1) (C0 (cen γ.1) (hmem γ)).R := by
      rw [hCR]
      exact hcen γ.1 hγQ
    refine ⟨hγQ, hGQ γ.1 hγQ, hCn, hrad, hhom, hexp, ?_⟩
    refine hWit Ac Ξ₁ J (ζ γ.1) (RegularCell.ofHasCenter (C0 (cen γ.1) (hmem γ)) (hcenC γ)) m hS1 hJ (hIsG γ.1 hγQ).1
      (hR1 γ.1 hγQ).1 hCn hrad hm0 hm1 ?_
    rw [(hR1 γ.1 hγQ).2.2 J hJ m hm0.le hm1.le]
    exact hlt
  · intro r' hr' ζ' hζ'
    have e := huniq r' hr' ζ' hζ'
    subst e
    obtain ⟨r, hrT, hcr, hrat⟩ := hTcov r' hr'
    refine ⟨⟨r, hrT⟩, ?_, fun l => hrat _ ?_⟩
    · show (ζ r').HasCenter (C0 (cen r) (hmem ⟨r, hrT⟩)).R
      rw [(hspec _ (hmem ⟨r, hrT⟩)).2.1, hcr]
      exact (hcen r' hr').2
    · show e0 (cen r) (hmem ⟨r, hrT⟩) l ∈ E (cen r)
      simp only [E, dif_pos (hmem ⟨r, hrT⟩)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
end CellDecompositionExists

end Desingularization.SemistableReduction.CubeTranslations

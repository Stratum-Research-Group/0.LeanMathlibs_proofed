import Desingularization.SemistableReduction.PolydiscInvariance.BallSupremumBound
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.BlowupDomination
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.pullback_eq_spanIn_of_mem_spec (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {y₀ y₁ : Subalgebra k A.K} (hy₀ : y₀ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hy₁ : y₁ ∈ Desingularization.LogRegularModels.spec y₀) :
    y₁ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s ∧ y₀ ≤ y₁ ∧ Desingularization.LogRegularModels.pullback A.space J y₁ = Desingularization.LogRegularModels.spanIn y₁ (Desingularization.LogRegularModels.pullback A.space J y₀) := by
  obtain ⟨hX, -, -, -, hVs, -, hMod, -, -, hos, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A hs
  have h := (hL.var.gen hVs hy₀).1 hy₁
  have hJs := (hL.idls.pull_idl hX hos hMod.1 hJ).1
  exact ⟨h.1, h.2, hL.idls.gen hVs hJs hy₀ h.1 h.2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.ballSup_le_idealNorm_gaussPoint_of_le (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hTS : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization k) (hWeightedBoundProperties : WeightedBoundProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.IsStable t) (hW : A.IsStable W) {w u : A.Point} (hw : w ∈ A.F.tube A.space) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.space) {y₀ : Subalgebra k A.K} (hy₀ : IsCenterOnNormalizedBlowup A.F t w y₀) (C₀ : Desingularization.LogRegularModels.LogCoordinates y₀ (A.uniformizerIdeal y₀))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F t W r u ≤ A.idealNorm W u → ballSup A.F t W r w ≤ A.idealNorm W w := by
  intro hBu
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, -, -, hot, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, -, hkl, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_wordAt hL hF A ht hy₀.1
  have hInvt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.uniformizerIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : ∀ f ∈ y₀, HasCoeffsIn y₀ (τ₀ f) := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, hcc, -, hsub, -⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have htw := ((hC.taylorExpansion A.K A.j A.F t W ht.1 hW.1 w hw y₀ hy₀ C₀ τ₀ hm₀ hT₀).2 r hr0 hr1)
  have htu := ((hC.taylorExpansion A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.pullback_eq_spanIn_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : Desingularization.LogRegularModels.pullback A.space W y₀ ⊆ y₀ := (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVt hJs hy₀.1).1
  have hsb := (hL.resolutionHypotheses_of_logRegularChartProperties.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  obtain ⟨f, hf, d, hfd⟩ := htw.2
  rw [← hfd, hnm]
  refine le_trans ?_ hBu
  have hfy₁ : f ∈ Desingularization.LogRegularModels.pullback A.space W y₁ := by
    rw [hpg]
    exact Submodule.subset_span hf
  have hBd : IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (ballSup A.F t W r u) := by
    refine ⟨fun d => ?_, fun d => ?_⟩
    · obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.uniformizerIdeal y₁ (isPoint_of_mem hL.var hVt hy₁) C₁).1 1
      have e : τ₁' = τ₁ := (hL.taylorPt A.K A.uniformizerIdeal y₁ (isPoint_of_mem hL.var hVt hy₁) C₁).2 τ₁' τ₁ hm₁' hm₁
        (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
        (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
      rw [← e]
      exact hu₁.1 (hk₁' y₁.one_mem f ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVt hJs hy₁).1 hfy₁) d)
    · rw [hWeightedBoundProperties.rp_const]
      exact htu.1 f hfy₁ d
  have hBd0 : IsBoundedOnPolydisc u (fun _ => r) (τ₀ f) (ballSup A.F t W r u) := by
    rw [hsub f]
    exact hWeightedBoundProperties.subst (fun _ => hr0) (fun _ => hr0) hBd (isBoundedOnPolydisc_of_hasZeroConstantCoeffIn hWeightedBoundProperties hcc hu₁ hr0 hr1)
  have h1 := hBd0.2 d
  rw [hWeightedBoundProperties.rp_const] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)) h1
  have hh : coeff d (τ₀ f) ∈ y₀ := hk₀' f (hfy hf) d
  rw [hgen.1 _ hh]
  have := le_gaussNorm hF.gauss hy₀.2 (hkl _ hh) 0
  rwa [coeff_zero_eq_constantCoeff_apply, isDeformation_composeList l] at this

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria

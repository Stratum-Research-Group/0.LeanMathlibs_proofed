import Desingularization.SemistableReduction.PolydiscInvariance.BallSupremumComparison
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.BallSupremumBound
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.ballSup_le_idealNorm_of_le_gaussPoint (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hTS : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization k) (hCB : SeriesCommuteSwapsWeightedBound k)
    (hCond : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall k) (hWeightedBoundProperties : WeightedBoundProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.IsStable t) (hW : A.IsStable W) {w u : A.Point} (hw : w ∈ A.F.tube A.space) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.space) {x₀ y₀ : Subalgebra k A.K} (hx₀ : IsCenterOnNormalizedBlowup A.F W w x₀) (hy₀ : IsCenterOnNormalizedBlowup A.F t w y₀)
    (hD : Desingularization.LogRegularModels.Dominates x₀ y₀) (C₀ : Desingularization.LogRegularModels.LogCoordinates y₀ (A.uniformizerIdeal y₀)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F t W r w ≤ A.idealNorm W w → ballSup A.F t W r u ≤ A.idealNorm W u := by
  intro hBw
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, hQπ, -, hot, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.space_and_blowup_properties hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, hkp, hkl, hπl, -, hicl⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.exists_wordAt hL hF A ht hy₀.1
  have hInvt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.uniformizerIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : PreservesCoeffs τ₀ y₀ := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, -, hcc', -, hsub'⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have hPt₁ : IsPoint y₁ := isPoint_of_mem hL.var hVt hy₁
  have hk₁ : PreservesCoeffs τ₁ y₁ := by
    obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.uniformizerIdeal y₁ hPt₁ C₁).1 1
    have e : τ₁' = τ₁ := (hL.taylorPt A.K A.uniformizerIdeal y₁ hPt₁ C₁).2 τ₁' τ₁ hm₁' hm₁
      (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
      (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
    rw [← e]; exact hk₁' y₁.one_mem
  have htu := ((hC.taylorExpansion A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.pullback_eq_spanIn_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : Desingularization.LogRegularModels.pullback A.space W y₀ ⊆ y₀ := (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVt hJs hy₀.1).1
  have hsb := (hL.resolutionHypotheses_of_logRegularChartProperties.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  have hBall := ((hCond A t W w x₀ y₀ C₀ τ₀ r ht.1 hW.1 hw hx₀ hy₀ hD hm₀ hT₀ hr0 hr1).1).1 hBw
  obtain ⟨m, hm, hxm, hnmw⟩ := hC.cn.pr_mono hW.1 hW.1 hx₀.1 ((hL.normalizedBlowupChartDescription.var hX hW.1.1).2.2.1 x₀ hx₀.1)
  have hwx : w ∈ A.F.tube {x₀} := ⟨hw.1, hw.2.1, x₀, rfl, hx₀.2⟩
  have hT : A.idealNorm W w = w.v m := hnmw w hwx
  have ht0 : 0 ≤ w.v m := w.nonneg m
  obtain ⟨τω, hτω, hτωm⟩ := hF.seriesExpansion_exists.word_hom l
  have hτωf : (⇑τω) = (composeList l).τ := funext hτω
  have hkτω : PreservesCoeffs τω y₀ := by rw [hτωf]; exact hkl
  obtain ⟨hπy, -, -, -, -, -, hπne⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVt hQπ.1 hy₀.1
  have h0rad : (0 : A.K) ∈ Desingularization.LogRegularModels.radical y₀ (A.uniformizerIdeal y₀) := ⟨y₀.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hkrad : ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical y₀ (A.uniformizerIdeal y₀)) := fun p hp => hF.keep.krad p.τ (hkp p hp) hπy (hπl p hp)
  have hrad2 := hF.seriesExpansion_exists.word_keeps l (S := Desingularization.LogRegularModels.radical y₀ (A.uniformizerIdeal y₀)) h0rad hkrad
  have hπτ : ∀ f ∈ A.uniformizerIdeal y₀, HasCoeffsIn (Desingularization.LogRegularModels.radical y₀ (A.uniformizerIdeal y₀)) (τω f) := fun f hf d => by
    rw [hτω]; exact hrad2 f (mem_radical_of_mem hπy hf) d
  have hComm : SeriesCommute y₀ τω τ₀ :=
    (hF.logSubmersiveTaylorSubstitution A.uniformizerIdeal y₀ C₀ τ₀ hPt₀ hπy hπne hm₀ hT₀ (composeList l) τω hτω hτωm hkτω hπτ).2.1
  have hNx : IsNormal x₀ := (hL.base.pt (isPoint_of_mem hL.var (hL.normalizedBlowupChartDescription.var hX hW.1.1).1 hx₀.1)).2.1
  have hiclm : Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback A.space W y₀) ⊆ Desingularization.LogRegularModels.spanIn x₀ {m} := by
    rw [← integralClosure_spanIn_singleton_eq hL.icl hNx hxm]
    apply hL.icl.mono hD.1
    intro x hx
    exact hL.icl.span.2.2.1 (Submodule.subset_span (pull_subset_of_dominates hD hx))
  have h0icl : (0 : A.K) ∈ Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback A.space W y₀) := by
    rw [← hL.icl.span.1]; exact Submodule.zero_mem _
  have hwicl := hF.seriesExpansion_exists.word_keeps l (S := Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback A.space W y₀)) h0icl (hicl W hW)
  have hBoundedOnPullback : ∀ s ∈ Desingularization.LogRegularModels.pullback A.space W y₀, IsBoundedOnPolydisc u (fun _ => r) (τ₀ s) (w.v m) := by
    intro s hs
    have hsy : s ∈ y₀ := hfy hs
    have hsicl : s ∈ Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback A.space W y₀) := hL.icl.span.2.2.1 (Submodule.subset_span hs)
    have hB1 : IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (compExpand τ₀ τω s) (w.v m) := by
      rw [hWeightedBoundProperties.dbl_iff]
      intro d e
      have he : coeff e (τω s) ∈ Desingularization.LogRegularModels.spanIn x₀ {m} := by rw [hτω]; exact hiclm (hwicl s hsicl e)
      obtain ⟨a, ha, hae⟩ := mem_spanIn_singleton_iff.1 he
      have hBa := hBall.1 a ha
      have hBm := hBall.2 m hm
      have hprod := hWeightedBoundProperties.mul (fun _ => hr0) hBa hBm
      rw [← map_mul, ← hae, one_mul] at hprod
      refine ⟨hprod.1 d, ?_⟩
      rw [hWeightedBoundProperties.rp_const, hWeightedBoundProperties.rp_const, one_pow, mul_one, ← hWeightedBoundProperties.rp_const]
      exact hprod.2 d
    have : Finite (composeList l).σ := (composeList l).fin
    have hB2 := hCB y₀ w τω τ₀ s r (w.v m) hy₀.2 hr0 hr1 hτωm hm₀ hkτω hk₀' hsy hComm hB1
    rw [hWeightedBoundProperties.dbl_iff] at hB2
    refine ⟨fun e => hu₁.1 (hy01 (hk₀' s hsy e)), fun e => ?_⟩
    have hce : coeff e (τ₀ s) ∈ y₀ := hk₀' s hsy e
    rw [hWeightedBoundProperties.rp_const, hgen.1 _ hce, ← hτωf]
    show (⨆ d, w.v (coeff d (τω (coeff e (τ₀ s))))) * r ^ Finsupp.degree e ≤ w.v m
    rw [Real.iSup_mul_of_nonneg (pow_nonneg hr0 _)]
    apply ciSup_le
    intro d
    have := (hB2 d e).2
    rw [hWeightedBoundProperties.rp_const, hWeightedBoundProperties.rp_const, one_pow, mul_one] at this
    exact this
  have hall : ∀ f ∈ Desingularization.LogRegularModels.pullback A.space W y₁, IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (w.v m) := by
    intro f hf
    rw [hpg] at hf
    unfold Desingularization.LogRegularModels.spanIn at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      rw [hsub' s (hy01 (hfy hs))]
      exact hWeightedBoundProperties.subst (fun _ => hr0) (fun _ => hr0) (hBoundedOnPullback s hs) (isBoundedOnPolydisc_of_hasZeroConstantCoeffIn hWeightedBoundProperties hcc' hu₁ hr0 hr1)
    | zero =>
      rw [map_zero]
      refine ⟨fun d => by simp, fun d => ?_⟩
      simp only [map_zero, toFun_zero, zero_mul]; exact ht0
    | add a b _ _ ha hb => rw [map_add]; exact (hWeightedBoundProperties.add (fun _ => hr0) ha hb).1
    | smul a b _ hb =>
      have e : a • b = (a : A.K) * b := rfl
      rw [e, map_mul]
      have := hWeightedBoundProperties.mul (fun _ => hr0) (bd_one_of_hasCoeffsIn hWeightedBoundProperties (hk₁ a a.2) hu₁ hr0 hr1) hb
      rwa [one_mul] at this
  obtain ⟨f, hf, d, hfd⟩ := htu.2
  rw [← hfd, ← hnm, hT]
  have := (hall f hf).2 d
  rwa [hWeightedBoundProperties.rp_const] at this

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria

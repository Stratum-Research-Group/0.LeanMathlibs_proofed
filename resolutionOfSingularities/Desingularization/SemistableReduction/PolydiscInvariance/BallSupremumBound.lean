import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.BlowupDomination
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 := by
  by_contra h
  exact h ((w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl))

theorem isBoundedOnPolydisc_of_hasZeroConstantCoeffIn (hWeightedBoundProperties : WeightedBoundProperties k) {σ σ' : Type} {R : Subalgebra k K} {c : σ → MvPowerSeries σ' K} (hc : HasZeroConstantCoeffIn R c)
    {u : Desingularization.LogRegularModels.SeminormPoint k K} (hu : u.HasCenter R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc u (fun _ => r) (c i) r := by
  intro i
  refine ⟨(hc i).2, fun d => hu.1 ((hc i).1 d), fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, (hc i).2, toFun_zero, zero_mul]
    exact hr0
  · have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
    have h1 : u.v (coeff d (c i)) ≤ 1 := (hu.2 _ ((hc i).1 d)).1
    have h2 : r ^ Finsupp.degree d ≤ r := pow_le_of_le_one hr0 hr1 hdeg
    calc u.v (coeff d (c i)) * r ^ Finsupp.degree d ≤ 1 * r :=
          mul_le_mul h1 h2 (pow_nonneg hr0 _) zero_le_one
      _ = r := one_mul r

theorem bd_one_of_hasCoeffsIn (hWeightedBoundProperties : WeightedBoundProperties k) {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F)
    {u : Desingularization.LogRegularModels.SeminormPoint k K} (hu : u.HasCenter R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsBoundedOnPolydisc u (fun _ => r) F 1 := by
  refine ⟨fun d => hu.1 (hF d), fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const]
  calc u.v (coeff d F) * r ^ Finsupp.degree d ≤ 1 * 1 :=
        mul_le_mul (hu.2 _ (hF d)).1 (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) zero_le_one
    _ = 1 := one_mul 1

end

variable [Desingularization.PerfectBaseField k]

theorem pullback_eq_spanIn_of_mem_spec (hL : Cubes.LocalAlgebraInputs k) (A : LocalizedFrame k) {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {y₀ y₁ : Subalgebra k A.K} (hy₀ : y₀ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hy₁ : y₁ ∈ Desingularization.LogRegularModels.spec y₀) :
    y₁ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s ∧ y₀ ≤ y₁ ∧ Desingularization.LogRegularModels.pullback A.space J y₁ = Desingularization.LogRegularModels.spanIn y₁ (Desingularization.LogRegularModels.pullback A.space J y₀) := by
  obtain ⟨hX, -, -, -, hVs, -, hMod, -, -, hos, -⟩ := space_and_blowup_properties hL A hs
  have h := (hL.var.gen hVs hy₀).1 hy₁
  have hJs := (hL.idls.pull_idl hX hos hMod.1 hJ).1
  exact ⟨h.1, h.2, hL.idls.gen hVs hJs hy₀ h.1 h.2⟩

theorem ballSup_le_idealNorm_gaussPoint_of_le (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (hC : Cubes.NormCalculus k) (hTS : TaylorMapsSubstituteAtGeneralization k) (hWeightedBoundProperties : WeightedBoundProperties k) (A : LocalizedFrame k)
    {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.IsStable t) (hW : A.IsStable W) {w u : A.Point} (hw : w ∈ A.F.tube A.space) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.space) {y₀ : Subalgebra k A.K} (hy₀ : IsCenterOnNormalizedBlowup A.F t w y₀) (C₀ : Desingularization.LogRegularModels.LogCoordinates y₀ (A.uniformizerIdeal y₀))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F t W r u ≤ A.idealNorm W u → ballSup A.F t W r w ≤ A.idealNorm W w := by
  intro hBu
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, -, -, hot, -⟩ := space_and_blowup_properties hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, -, hkl, -, -, -⟩ := exists_wordAt hL hF A ht hy₀.1
  have hInvt : IsStable A.c A.space t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.uniformizerIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : ∀ f ∈ y₀, HasCoeffsIn y₀ (τ₀ f) := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, hcc, -, hsub, -⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have htw := ((hC.taylorExpansion A.K A.j A.F t W ht.1 hW.1 w hw y₀ hy₀ C₀ τ₀ hm₀ hT₀).2 r hr0 hr1)
  have htu := ((hC.taylorExpansion A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := pullback_eq_spanIn_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : Desingularization.LogRegularModels.pullback A.space W y₀ ⊆ y₀ := (idealSheaf_apply_fg_and_ne_zero hL hVt hJs hy₀.1).1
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
      exact hu₁.1 (hk₁' y₁.one_mem f ((idealSheaf_apply_fg_and_ne_zero hL hVt hJs hy₁).1 hfy₁) d)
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

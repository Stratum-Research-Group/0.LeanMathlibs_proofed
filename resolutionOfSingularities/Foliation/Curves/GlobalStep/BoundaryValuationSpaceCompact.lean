import Foliation.Curves.GlobalStep.BoundaryValuationSpaceBasics

namespace Foliation.Curves.GlobalStep.FrameOfVariety
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isCosupportedIn_self {W : Model k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) : IsCosupportedIn W I I :=
  fun R hR _ hf => ⟨isCoherentIdeal_subset hW hI hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem inorm_mono {V : Model k K} (hV : IsNormalVariety V) {I J : IdealSheaf k K} (hI : IsCoherentIdeal V I) (hJ : IsCoherentIdeal V J)
    (hIJ : ∀ R ∈ V, I R ⊆ J R) {w : SeminormPoint k K} (hw : ∃ R ∈ V, w.HasCenter R) : idealNorm V I w ≤ idealNorm V J w := by
  obtain ⟨R, hR, hc⟩ := hw
  obtain ⟨-, -, T, hT, ⟨f, hfT, -⟩, hIR⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV) hI hR
  have hTR : T ⊆ R := fun x hx => isCoherentIdeal_subset hV hI hR (by rw [hIR]; exact Submodule.subset_span hx)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm hV hR hc hT ⟨f, hfT⟩ hTR hIR
  obtain ⟨-, -, T', hT', ⟨f', hfT', -⟩, hJR⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV) hJ hR
  have hT'R : T' ⊆ R := fun x hx => isCoherentIdeal_subset hV hJ hR (by rw [hJR]; exact Submodule.subset_span hx)
  have h2 := ((ChartProperties.valuationPointAxioms k).norm hV hR hc hT' ⟨f', hfT'⟩ hT'R hJR).2
  rw [hg]
  exact h2 g (hIJ R hR (by rw [hIR]; exact Submodule.subset_span hgT))

theorem negLogIdealNormOnLocus_self {W : Model k K} {β : IdealSheaf k K} : negLogIdealNormOnLocus W β W β = fun _ => 1 := by
  funext w
  show -Real.log (idealNorm W β w.1) = 1
  rw [w.2.2, Real.log_exp]; ring

section frame
variable {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
include hW hβ

theorem compactSpace_LT : CompactSpace (AnalyticFrameLocus W β) := by
  have h := (normalizedTubePointsCompact k K 0 (GradedVarietyWithBoundary.ofVariety W hW β hβ)).1
  exact (@isCompact_iff_compactSpace _ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normTopology _).mp h

theorem exists_isFrameSupportedIdeal_separating {w w' : AnalyticFrameLocus W β} (hne : w ≠ w') :
    ∃ J, IsFrameSupportedIdeal W β J ∧ idealNorm W J w.pt ≠ idealNorm W J w'.pt := by
  by_contra h
  push_neg at h
  apply hne
  apply Subtype.ext
  apply (normalizedTubePointsCompact k K 0 (GradedVarietyWithBoundary.ofVariety W hW β hβ)).2.1 w.pt w.2 w'.pt w'.2
  show @nhds _ (analyticFrameTopology W β) w.pt = @nhds _ (analyticFrameTopology W β) w'.pt
  rw [nhds_iInf, nhds_iInf]
  refine iInf_congr fun J => ?_
  rw [nhds_induced, nhds_induced, h J.1 J.2]

theorem t2Space_LT : T2Space (AnalyticFrameLocus W β) := by
  refine ⟨fun w w' hne => ?_⟩
  obtain ⟨J, hJ, hne'⟩ := exists_isFrameSupportedIdeal_separating hW hβ hne
  have hc := continuous_inorm hW hβ (isModel_ofVariety_self hW hβ) hJ.1
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne'
  exact ⟨_, _, hu.preimage hc, hv.preimage hc, hxu, hyv, huv.preimage _⟩

theorem inorm_le_one {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W' J) (w : AnalyticFrameLocus W β) : idealNorm W' J w.pt ≤ 1 :=
  ((ChartProperties.valuationPointAxioms k).norm_ops (isVariety_of_isModel hW hβ hW') hJ hJ (exists_centre_on_model hW hβ hW' w)).2.2.2.2.2.1

theorem inorm_pos_of_isFrameSupportedIdeal {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J) (w : AnalyticFrameLocus W β) : 0 < idealNorm W J w.pt :=
  inorm_pos_of_isCosupportedIn hW hβ (isModel_ofVariety_self hW hβ) hJ.1 ((isCosupportedIn_iff_pull hW hβ subset_rfl).1 hJ.2) w

theorem continuous_negLogIdealNormOnLocus {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J) : Continuous (negLogIdealNormOnLocus W β W J) := by
  have hc := continuous_inorm hW hβ (isModel_ofVariety_self hW hβ) hJ.1
  show Continuous (fun w : AnalyticFrameLocus W β => -Real.log (idealNorm W J w.pt))
  exact (hc.log fun w => (inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w).ne').neg

theorem continuous_of_mem_rationalIdealFunctions {ψ : AnalyticFrameLocus W β → ℝ} (h : ψ ∈ rationalIdealFunctions W β) : Continuous ψ := by
  unfold rationalIdealFunctions at h
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨J, hJ, rfl⟩ := hx; exact continuous_negLogIdealNormOnLocus hW hβ hJ
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul q x _ hx =>
    have : q • x = fun w => (q : ℝ) * x w := by funext w; simp [Rat.smul_def]
    rw [this]; exact continuous_const.mul hx

theorem isFrameSupportedIdeal_self : IsFrameSupportedIdeal W β β := ⟨hβ, isCosupportedIn_self hW hβ⟩

theorem const_mem_rationalIdealFunctions (q : ℚ) : (fun _ => (q : ℝ)) ∈ rationalIdealFunctions W β := by
  have h : (fun _ : AnalyticFrameLocus W β => (q : ℝ)) = q • negLogIdealNormOnLocus W β W β := by
    rw [negLogIdealNormOnLocus_self]; funext w; simp [Rat.smul_def]
  rw [h]
  exact Submodule.smul_mem _ q (Submodule.subset_span ⟨β, FrameOfVariety.isFrameSupportedIdeal_self hW hβ, rfl⟩)

theorem negLogIdealNormOnLocus_bounded {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J) :
    ∃ N : ℕ, ∀ w : AnalyticFrameLocus W β, 0 ≤ negLogIdealNormOnLocus W β W J w ∧ negLogIdealNormOnLocus W β W J w ≤ N := by
  obtain ⟨N, hN⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hJ.1 hβ hJ.2
  refine ⟨N, fun w => ⟨?_, ?_⟩⟩
  · have hp := inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w
    have h1 := inorm_le_one hW hβ (isModel_ofVariety_self hW hβ) hJ.1 w
    exact neg_nonneg.2 (Real.log_nonpos hp.le h1)
  · have hc := exists_centre_on_model hW hβ (isModel_ofVariety_self hW hβ) w
    have hle : idealNorm W (powIdeal β N) w.pt ≤ idealNorm W J w.pt :=
      inorm_mono hW (((ChartProperties.idealSheafAxioms k).ops hβ hβ).2.2.1 N) hJ.1 (fun R hR => hN N le_rfl R hR) hc
    have hpw : idealNorm W (powIdeal β N) w.pt = Real.exp (-1) ^ N := by
      rw [((ChartProperties.valuationPointAxioms k).norm_ops hW hβ hβ hc).2.2.1 N]
      rw [show idealNorm W β w.pt = Real.exp (-1) from w.2.2]
    rw [hpw, ← Real.exp_nat_mul] at hle
    have := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at this
    show -Real.log (idealNorm W J w.pt) ≤ N
    linarith

end frame

end

theorem bModelIsModelDominatesBoth : BModelIsModelDominatesBoth.{u} := by
  intro k K _ _ _ _ D X W β hX hF J hJ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hXv : IsNormalVariety X := hX.1
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hWJ : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  refine ⟨⟨?_, fun R => (((modelProperties k).isVariety_and_modif_of_isModel (isModel_nbl hW hβ hJ)).2.2.2.2.2 R).symm⟩, fun J' hJ' => ?_, ?_⟩
  · obtain ⟨J₀, hJ₀, hc₀, hWeq, hpr⟩ := hF.1
    have hpi : IsCoherentIdeal X (nonGoodLocusIdeal D X) := hX.2.1
    have hOWX : LiesOver W X := by rw [hWeq]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ₀).2.1.1
    have hpiW : IsCoherentIdeal W (nonGoodIdealPullback D X) := ((ChartProperties.idealSheafAxioms k).pull_idl hXv (isOpenIn_self hW) hOWX hpi).1
    have hJpi : IsCosupportedIn W J (nonGoodIdealPullback D X) := isCosupportedIn_trans hW hβ hJ.1 hpiW hJ.2 hF.2.2.1
    have hq1 : (GradedVarietyWithBoundary.ofVariety X hXv (nonGoodLocusIdeal D X) hpi).IsAdmissibleIdeal X J₀ :=
      ⟨hJ₀, trivialGrading_isInvariantIdeal hJ₀, (isCosupportedIn_iff_pull hXv hpi subset_rfl).1 hc₀⟩
    have hq2 : (GradedVarietyWithBoundary.ofVariety X hXv (nonGoodLocusIdeal D X) hpi).IsAdmissibleIdeal (normalizedBlowup X J₀) J := by
      rw [← hWeq]; exact ⟨hJ.1, trivialGrading_isInvariantIdeal hJ.1, hJpi⟩
    obtain ⟨J'', d, hq'', heq, -⟩ := blowupOfBlowupIsBlowup k K 0 (GradedVarietyWithBoundary.ofVariety X hXv (nonGoodLocusIdeal D X) hpi) J₀ J hq1 hq2
    refine ⟨J'', hq''.1, (isCosupportedIn_iff_pull hXv hpi subset_rfl).2 hq''.2.2, ?_, ?_⟩
    · have heq' : normalizedBlowup X J'' = normalizedBlowup (normalizedBlowup X J₀) J := heq
      rw [heq', ← hWeq]
    · intro R' hR'
      obtain ⟨R, hR, hd⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1 R' hR'
      obtain ⟨g, hg, hgR⟩ := hpr R hR
      refine ⟨g, hg, ?_⟩
      have hloc : IsLocalSubalgebra R' := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hWJ hR'
      rw [← (ChartProperties.idealSheafAxioms k).pull_pull hXv hW hOWX hloc ⟨R, hR, hd⟩, (ChartProperties.idealSheafAxioms k).pull_at hW hR hloc hd, hgR,
        FrameOfVariety.spanIn_spanIn_of_le hd.1]
  · have hJ'1 := hJ'.1
    have hmul := (ChartProperties.normalizedBlowupProperties k).mul hW hJ.1 hJ'1
    have hmul' := (ChartProperties.normalizedBlowupProperties k).mul hW hJ'1 hJ.1
    have hover : ∀ {I I' : IdealSheaf k K}, IsCoherentIdeal W I → IsCoherentIdeal W I' → LiesOver (normalizedBlowup (normalizedBlowup W I) (pullback W I')) (normalizedBlowup W I) := by
      intro I I' hI hI'
      have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hI
      exact ((ChartProperties.normalizedBlowupChartDescription k).var hv.1 ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hv.1) hv.2.1.1 hI').1).2.1.1
    refine ⟨by rw [hmul.1]; exact hover hJ.1 hJ'1, by rw [hmul.2, hmul'.1]; exact hover hJ'1 hJ.1, ?_⟩
    intro W' hW' h1 h2
    have hO : LiesOver W' W := over_trans h1 ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1
    have hpt : ∀ R ∈ W', IsPoint R := fun R hR => FrameOfVariety.isPoint_of_mem_isVariety hW' hR
    have hmI : IsCoherentIdeal W (mulIdeal J J') := ((ChartProperties.idealSheafAxioms k).ops hJ.1 hJ'1).1
    refine ((ChartProperties.normalizedBlowupProperties k).over_iff hW hmI hpt hO).1 (fun R hR => ?_)
    obtain ⟨a, ha⟩ := ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJ.1 hpt hO).2 h1 R hR
    obtain ⟨b, hb⟩ := ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJ'1 hpt hO).2 h2 R hR
    obtain ⟨R0, hR0, hd⟩ := hO R hR
    refine ⟨a * b, ?_⟩
    rw [((ChartProperties.idealSheafAxioms k).pull_ops hW (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW' hR) ⟨R0, hR0, hd⟩).1]
    exact mulIdeal_eq_spanIn_mul ha hb
  · obtain ⟨M, hM⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hJ.1 hβ hJ.2
    exact ⟨M, fun R hR => hM M le_rfl R hR⟩

theorem idealValueContinuousOnCompactSpace : IdealValueContinuousOnCompactSpace.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  exact ⟨fun J hJ => continuous_inorm hW hβ (isModel_ofVariety_self hW hβ) hJ, compactSpace_LT hW hβ, t2Space_LT hW hβ,
    fun w => w.2.1.2.1⟩

theorem uniqueCentreOnBModel : UniqueCentreOnBModel.{u} := by
  intro k K _ _ _ _ D X W β hX hF J hJ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hm := isModel_nbl hW hβ hJ
  refine ⟨fun w => (modelProperties k).existsUnique_center hm (pt_mem_tube hW hβ w), fun w R' hR' hc R hR hcR => ?_,
    fun I hI => continuous_inorm hW hβ hm hI⟩
  obtain ⟨R0, hR0, hd⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1 R' hR'
  have := (ChartProperties.valuationPointAxioms k).cen_uniq hW hR0 hR (centre_of_dominates hc hd) hcR
  rw [← this]; exact hd

theorem rationalFunctionsContinuousBounded : RationalFunctionsContinuousBounded.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  exact ⟨fun ψ hψ => continuous_of_mem_rationalIdealFunctions hW hβ hψ, negLogIdealNormOnLocus_self, fun q => const_mem_rationalIdealFunctions hW hβ q,
    fun J hJ => negLogIdealNormOnLocus_bounded hW hβ hJ⟩

end Foliation.Curves.GlobalStep.FrameOfVariety

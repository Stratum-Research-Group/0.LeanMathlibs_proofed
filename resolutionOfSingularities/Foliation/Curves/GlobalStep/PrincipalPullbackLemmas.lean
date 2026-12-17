import Foliation.Curves.GlobalStep.StructureOfCompactUnionReduction
import Foliation.Curves.GlobalStep.SecondBlowupBasics

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem pull_subset_of_dominates' {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) : pullback W J R ⊆ R := by
  rw [Seeing.pull_eq_spanIn hW J hR₀ hRl hd]
  exact Seeing.spanIn_subset_of_subset (fun x hx => hd.1 (Seeing.isCoherentIdeal_subset hW hJ hR₀ hx))

theorem pull_subset_of_negLogIdealNorm_le {W V : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hV : IsNormalVariety V)
    (hO : LiesOver V W) {I J : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hJ : IsFrameSupportedIdeal W β J) {R : Subalgebra k K} (hR : R ∈ V)
    {b : K} (hb : pullback W J R = spanIn R {b})
    (hineq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W J w.pt ≤ negLogIdealNorm W I w.pt) :
    pullback W I R ⊆ pullback W J R := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
  have hRp : IsPoint R := Seeing.isPoint_of_mem_isVariety hV hR
  have hb0 : b ≠ 0 := Seeing.pull_generator_ne_zero hW hJ.1 hR₀ hd hb
  have hIR : pullback W I R ⊆ R := pull_subset_of_dominates' hW hI.1 hR₀ hRl hd
  intro f hf
  have key : f / b ∈ R := by
    by_cases h1 : (1 : K) ∈ pullback W β R
    · have hu : IsUnitIn R b := Seeing.pull_generator_isUnitIn_of_one_mem_pull hW hβ hJ.1 hJ.2 hR₀ hRl hd h1 hb
      rw [div_eq_mul_inv]; exact R.mul_mem (hIR hf) hu.2.2
    · rw [(ChartProperties.valuativeCriterion k).mem hRp]
      intro w hwt hc
      obtain ⟨w', hw', t, ht, hpow, hc'⟩ := Seeing.exists_isRpow_mem_analyticFrameSet_centre hW hβ hO hR h1 hwt hc
      let wl : AnalyticFrameLocus W β := ⟨w', hw'⟩
      have hi : negLogIdealNorm W J w' ≤ negLogIdealNorm W I w' := hineq wl hc'
      have hJv : idealNorm W J w' = w'.v b := Seeing.inorm_eq_v_generator hW hV hO hJ.1 hR hc' hb
      have hIpos : 0 < idealNorm W I w' := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hI wl
      have hJpos : 0 < idealNorm W J w' := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hJ wl
      have hle : idealNorm W I w' ≤ idealNorm W J w' := by
        unfold negLogIdealNorm at hi
        exact (Real.log_le_log_iff hIpos hJpos).1 (by linarith)
      have hIV : IsCoherentIdeal V (pullback W I) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hV) hO hI.1).1
      obtain ⟨-, -, T, hTf, ⟨g0, hg0T, -⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hV) hIV hR
      have hTR : T ⊆ R := fun x hx => hIR (hT ▸ Submodule.subset_span hx)
      have hfv : w'.v f ≤ idealNorm V (pullback W I) w' :=
        ((ChartProperties.valuationPointAxioms k).norm hV hR hc' hTf ⟨g0, hg0T⟩ hTR hT).2 f hf
      rw [(ChartProperties.valuationPointAxioms k).norm_pull hW hV hO hI.1 ⟨R, hR, hc'⟩] at hfv
      have e1 : w'.v f = w.v f ^ t := hpow.2 f
      have e2 : w'.v b = w.v b ^ t := hpow.2 b
      have hfb : w.v f ≤ w.v b := by
        have h' : w.v f ^ t ≤ w.v b ^ t := by rw [← e1, ← e2, ← hJv]; linarith
        exact (Real.rpow_le_rpow_iff (w.nonneg _) (w.nonneg _) ht).1 h'
      rw [Seeing.pt_v_div w hwt f hb0]
      have hbpos : 0 < w.v b := Seeing.pt_v_pos w hwt hb0
      exact (div_le_one hbpos).2 hfb
  rw [hb]
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨f / b, key⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  show f / b * b = f
  field_simp

theorem principal_pull_mulIdeal_of_dominates {W : Model k K} (hW : IsNormalVariety W) {I J : IdealSheaf k K} {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (hI : IsPrincipalAt (pullback W I) R)
    (hJ : IsPrincipalAt (pullback W J) R) : IsPrincipalAt (pullback W (mulIdeal I J)) R := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb⟩ := hJ
  rw [IsPrincipalAt, ((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨R₀, hR₀, hd⟩).1]
  exact ⟨a * b, mulIdeal_eq_spanIn_mul_of_principal ha hb⟩

theorem principal_pull_powIdeal_of_dominates {W : Model k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (hI : IsPrincipalAt (pullback W I) R) (n : ℕ) :
    IsPrincipalAt (pullback W (powIdeal I n)) R := by
  obtain ⟨a, ha⟩ := hI
  rw [IsPrincipalAt, ((ChartProperties.idealSheafAxioms k).pull_ops (I := I) (J := I) hW hRl ⟨R₀, hR₀, hd⟩).2.2 n]
  refine ⟨a ^ n, ?_⟩
  show (((Submodule.span R (pullback W I R)) ^ n : Submodule R K) : Set K) = spanIn R {a ^ n}
  rw [ha]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem pull_addIdeal_eq_left_of_subset {W : Model k K} (hW : IsNormalVariety W) {X n : IdealSheaf k K} {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (h : pullback W n R ⊆ pullback W X R) :
    pullback W (addIdeal X n) R = pullback W X R := by
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨R₀, hR₀, hd⟩).2.1]
  show spanIn R (pullback W X R ∪ pullback W n R) = pullback W X R
  rw [Set.union_eq_left.2 h]
  exact spanIn_pull_eq W X R

theorem pull_addIdeal_eq_right_of_subset {W : Model k K} (hW : IsNormalVariety W) {X n : IdealSheaf k K} {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (h : pullback W X R ⊆ pullback W n R) :
    pullback W (addIdeal X n) R = pullback W n R := by
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨R₀, hR₀, hd⟩).2.1]
  show spanIn R (pullback W X R ∪ pullback W n R) = pullback W n R
  rw [Set.union_eq_right.2 h]
  exact spanIn_pull_eq W n R

theorem principal_pull_of_dominates {W V : Model k K} (hW : IsNormalVariety W) (hV : IsNormalVariety V) (hVW : LiesOver V W) {J : IdealSheaf k K}
    {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ V) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (h : IsPrincipalAt (pullback W J) R₀) :
    IsPrincipalAt (pullback W J) R := by
  obtain ⟨RW, hRW, hdW⟩ := hVW R₀ hR₀
  obtain ⟨e, he⟩ := h
  exact ⟨e, Seeing.pull_principal_of_dominates hW J hRW (Seeing.isLocalSubalgebra_of_mem_isVariety hV hR₀) hRl hdW hd he⟩

theorem negLogIdealNorm_nonneg_of_isFrameSupportedIdeal {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {J : IdealSheaf k K}
    (hJ : IsFrameSupportedIdeal W β J) (w : AnalyticFrameLocus W β) : 0 ≤ negLogIdealNorm W J w.pt := by
  unfold negLogIdealNorm
  have h1 := FrameOfVariety.inorm_le_one hW hβ (FrameOfVariety.isModel_ofVariety_self hW hβ) hJ.1 w
  have h0 := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w
  have := Real.log_nonpos h0.le h1
  linarith

theorem principal_gluingIdeal_of_negLogIdealNorm_le_n {W V : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hV : IsNormalVariety V)
    (hO : LiesOver V W) {J' d n : IdealSheaf k K} (N' : ℕ) (hJ' : IsFrameSupportedIdeal W β J') (hd : IsFrameSupportedIdeal W β d) (hn : IsFrameSupportedIdeal W β n)
    {R : Subalgebra k K} (hR : R ∈ V) (pJ' : IsPrincipalAt (pullback W J') R) (pd : IsPrincipalAt (pullback W d) R)
    (hineq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W (mulIdeal (powIdeal J' N') d) w.pt ≤ negLogIdealNorm W n w.pt) :
    IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal J' N') d) n)) R := by
  obtain ⟨R₀, hR₀, hdm⟩ := hO R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
  obtain ⟨b, hb⟩ := principal_pull_mulIdeal_of_dominates hW hR₀ hRl hdm (principal_pull_powIdeal_of_dominates hW hR₀ hRl hdm pJ' N') pd
  have hsub := pull_subset_of_negLogIdealNorm_le hW hβ hV hO hn (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ' N') hd) hR hb hineq
  rw [IsPrincipalAt, pull_addIdeal_eq_left_of_subset hW hR₀ hRl hdm hsub]
  exact ⟨b, hb⟩

theorem principal_gluingIdeal_of_negLogIdealNorm_n_le {W V : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hV : IsNormalVariety V)
    (hO : LiesOver V W) {J'' d n : IdealSheaf k K} (N' : ℕ) (hJ'' : IsFrameSupportedIdeal W β J'') (hd : IsFrameSupportedIdeal W β d) (hn : IsFrameSupportedIdeal W β n)
    {R : Subalgebra k K} (hR : R ∈ V) (pn : IsPrincipalAt (pullback W n) R)
    (hineq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W n w.pt ≤ negLogIdealNorm W (mulIdeal (powIdeal J'' N') d) w.pt) :
    IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal J'' N') d) n)) R := by
  obtain ⟨R₀, hR₀, hdm⟩ := hO R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
  obtain ⟨b, hb⟩ := pn
  have hsub := pull_subset_of_negLogIdealNorm_le hW hβ hV hO (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'' N') hd) hn hR hb hineq
  rw [IsPrincipalAt, pull_addIdeal_eq_right_of_subset hW hR₀ hRl hdm hsub]
  exact ⟨b, hb⟩

theorem principal_pull_Jst_of_factors {W : Model k K} (hW : IsNormalVariety W) {I₀ I₁ n₀ d₀ n₁ d₁ : IdealSheaf k K} {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (h1 : IsPrincipalAt (pullback W I₀) R)
    (h2 : IsPrincipalAt (pullback W I₁) R) (h3 : IsPrincipalAt (pullback W n₀) R) (h4 : IsPrincipalAt (pullback W d₀) R)
    (h5 : IsPrincipalAt (pullback W n₁) R) (h6 : IsPrincipalAt (pullback W d₁) R) :
    IsPrincipalAt (pullback W (mulIdeal (mulIdeal (mulIdeal (mulIdeal (mulIdeal I₀ I₁) n₀) d₀) n₁) d₁)) R :=
  principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd (principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd (principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd
    (principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd (principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd h1 h2) h3) h4) h5) h6

theorem over_blowup_and_centre_eq_of_principal {W : Model k K} (hW : IsNormalVariety W) {J Ja : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hJa : IsCoherentIdeal W Ja)
    {O : Model k K} (hOa : O ⊆ normalizedBlowup W Ja) (hp : ∀ R ∈ O, IsPrincipalAt (pullback W J) R) :
    LiesOver O (normalizedBlowup W J) ∧ ∀ (w : SeminormPoint k K) (R R' : Subalgebra k K), R ∈ O → R' ∈ normalizedBlowup W J → w.HasCenter R →
      w.HasCenter R' → (∃ R₁ ∈ normalizedBlowup W Ja, Dominates R' R₁) → R = R' := by
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ
  have hOW : LiesOver O W := fun R hR => hva.2.1.1 R (hOa hR)
  have hov : LiesOver O (normalizedBlowup W J) :=
    ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJ (fun R hR => Seeing.isPoint_of_mem_isVariety hva.1 (hOa hR)) hOW).1 hp
  refine ⟨hov, fun w R R' hR hR' hc hc' hR₁ => ?_⟩
  obtain ⟨R'', hR'', hd⟩ := hov R hR
  have e1 : R'' = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hv.1 hR'' hR' (Seeing.centre_of_dominates hc hd) hc'
  obtain ⟨R₁, hR₁, hd₁⟩ := hR₁
  have e2 : R₁ = R := (ChartProperties.valuationPointAxioms k).cen_uniq hva.1 hR₁ (hOa hR) (Seeing.centre_of_dominates hc' hd₁) hc
  have hle : R ≤ R' := e2 ▸ hd₁.1
  rw [← e1] at hle ⊢
  exact le_antisymm hle hd.1

end

end

end Foliation.Curves.GlobalStep

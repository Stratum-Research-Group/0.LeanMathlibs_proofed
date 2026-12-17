import Foliation.Curves.GlobalStep.GluingIdealsConstruction
import Foliation.Curves.GlobalStep.ImprovingStructures

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem ne_zero_of_pull_eq_spanIn_singleton {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {y R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ W) (hd : Dominates y R₁) {g : K} (h : pullback W J y = spanIn y {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hJ hR₁
  have hf : f ∈ pullback W J y := Submodule.subset_span ⟨R₁, hR₁, hd, hT ▸ Submodule.subset_span hfT⟩
  rw [h] at hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
  rw [smul_zero] at hc
  exact hf0 hc.symm

theorem pull_factors_principal_of_pull_mulIdeal_principal {W : Model k K} (hW : IsNormalVariety W) {y : Subalgebra k K} (hy : IsLocalSubalgebra y) (hdom : ∃ R ∈ W, Dominates y R)
    {X Y : IdealSheaf k K} {g : K} (hg : g ≠ 0) (h : pullback W (mulIdeal X Y) y = spanIn y {g}) :
    (∃ a, a ≠ 0 ∧ pullback W X y = spanIn y {a}) ∧ (∃ b, b ≠ 0 ∧ pullback W Y y = spanIn y {b}) := by
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hy hdom).1] at h
  exact ⟨principal_left_of_mulIdeal_principal hy (spanIn_pull_eq _ _ _) hg h, principal_right_of_mulIdeal_principal hy (spanIn_pull_eq _ _ _) hg h⟩

theorem pull_principal_of_powIdeal_principal {W : Model k K} {y : Subalgebra k K} (hy : IsLocalSubalgebra y) {J : IdealSheaf k K} {N : ℕ} (hN : 0 < N) {a : K}
    (ha : a ≠ 0) (h : powIdeal (pullback W J) N y = spanIn y {a}) : ∃ b, pullback W J y = spanIn y {b} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h' : Submodule.span y (pullback W J y) * Submodule.span y (pullback W J y) ^ n = Submodule.span y {a} := by
    rw [← pow_succ']
    exact SetLike.coe_injective h
  obtain ⟨b, -, hb⟩ := (ChartProperties.subalgebraSpectrumProperties k).princ_factor hy ha h'
  refine ⟨b, ?_⟩
  rw [← spanIn_pull_eq]
  unfold spanIn
  rw [hb]

theorem dominates_blowup_of_gluingIdeal_principal_of_negLogIdealNorm_lt {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J' d n : IdealSheaf k K} {N' : ℕ}
    (hN' : 0 < N') (hJ' : IsFrameSupportedIdeal W β J') (hd : IsFrameSupportedIdeal W β d) (hn : IsFrameSupportedIdeal W β n) {y R₁ : Subalgebra k K}
    (hyL : IsLocalSubalgebra y) (hyN : IsNormal y) (hR₁ : R₁ ∈ W) (hdy : Dominates y R₁) (w : AnalyticFrameLocus W β) (hwy : w.pt.HasCenter y)
    (hI : ∃ g, g ≠ 0 ∧ pullback W (addIdeal (mulIdeal (powIdeal J' N') d) n) y = spanIn y {g})
    (hineq : negLogIdealNorm W (mulIdeal (powIdeal J' N') d) w.pt < negLogIdealNorm W n w.pt) :
    ∃ R' ∈ normalizedBlowup W J', Dominates y R' := by
  have hP : IsFrameSupportedIdeal W β (mulIdeal (powIdeal J' N') d) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ' N') hd
  have hwR₁ : w.pt.HasCenter R₁ := FrameOfVariety.centre_of_dominates hwy hdy
  obtain ⟨g, hg0, hg⟩ := hI
  have hpullI : pullback W (addIdeal (mulIdeal (powIdeal J' N') d) n) y =
      spanIn y ((mulIdeal (powIdeal J' N') d) R₁ ∪ n R₁) := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hW hR₁ hyL hdy]
    exact FrameOfVariety.spanIn_spanIn_of_le hdy.1 _
  rw [hpullI] at hg
  obtain ⟨t, ht, ht0, htg⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hyL hg0 hg
  have htP : t ∈ (mulIdeal (powIdeal J' N') d) R₁ := by
    rcases ht with ht | ht
    · exact ht
    exfalso
    obtain ⟨-, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hP.1 hR₁
    have hTsub : T ⊆ R₁ := fun x hx => FrameOfVariety.isCoherentIdeal_subset hW hP.1 hR₁ (hT ▸ Submodule.subset_span hx)
    obtain ⟨⟨g1, hg1T, hg1⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm hW hR₁ hwR₁ hTf ⟨f0, hf0T⟩ hTsub hT
    obtain ⟨-, -, T', hTf', ⟨f0', hf0T', -⟩, hT'⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hn.1 hR₁
    have hTsub' : T' ⊆ R₁ := fun x hx => FrameOfVariety.isCoherentIdeal_subset hW hn.1 hR₁ (hT' ▸ Submodule.subset_span hx)
    have htn : w.pt.v t ≤ idealNorm W n w.pt := ((ChartProperties.valuationPointAxioms k).norm hW hR₁ hwR₁ hTf' ⟨f0', hf0T'⟩ hTsub' hT').2 t ht
    have hg1P : g1 ∈ (mulIdeal (powIdeal J' N') d) R₁ := hT ▸ Submodule.subset_span hg1T
    have hg1y : g1 ∈ spanIn y {t} := htg ▸ Submodule.subset_span (Or.inl hg1P)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hg1y
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have htR : t ∈ R₁ := FrameOfVariety.isCoherentIdeal_subset hW hn.1 hR₁ ht
    have hv : w.pt.v g1 ≤ w.pt.v t := by
      rw [← hr, w.pt.mul _ (hwy.1 r.2) _ (hwy.1 (hdy.1 htR))]
      exact mul_le_of_le_one_left (w.pt.nonneg _) (hwy.2 r r.2).1
    have hle : idealNorm W (mulIdeal (powIdeal J' N') d) w.pt ≤ idealNorm W n w.pt := by rw [hg1]; linarith
    have hpos := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hP w
    have := Real.log_le_log hpos hle
    unfold negLogIdealNorm at hineq
    linarith
  have hPy : pullback W (mulIdeal (powIdeal J' N') d) y = spanIn y {t} := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hW hR₁ hyL hdy]
    have htg' : Submodule.span y ((mulIdeal (powIdeal J' N') d) R₁ ∪ n R₁) = Submodule.span y {t} :=
      SetLike.coe_injective htg
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [← htg']; exact Submodule.span_mono Set.subset_union_left
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span htP
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hyL ⟨R₁, hR₁, hdy⟩).1] at hPy
  obtain ⟨a, ha0, ha⟩ := principal_left_of_mulIdeal_principal hyL (spanIn_pull_eq _ _ _) ht0 hPy
  rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := J') (J := J') hW hyL ⟨R₁, hR₁, hdy⟩).2.2 N'] at ha
  obtain ⟨b, hb⟩ := pull_principal_of_powIdeal_principal hyL hN' ha0 ha
  refine (ChartProperties.normalizedBlowupChartDescription k).up hW hJ'.1 hR₁ hyL hyN hdy ⟨b, ?_⟩
  rw [← (ChartProperties.idealSheafAxioms k).pull_at hW hR₁ hyL hdy]
  exact hb

end

end

theorem gluedModel_dominates_sides : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β, ∀ w : AnalyticFrameLocus W β, ∀ R ∈ E.gluedModel, w.pt.HasCenter R →
      (E.pairData.ψ w ≤ 18/5 → ∃ R' ∈ normalizedBlowup W E.side.secondModelIdeal, Dominates R R') ∧
      (17/5 ≤ E.pairData.ψ w → ∃ R' ∈ normalizedBlowup W E.mirrorSide.secondModelIdeal, Dominates R R') := by
  intro k K _ _ _ _ D X W β hX hF E w R hR hc
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, -, hval, hJst⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  have hJ'0 := E.side.secondBlowupOpenInModel.1
  have hJ'1 := E.mirrorSide.secondBlowupOpenInModel.1
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hv.1 hR)
  obtain ⟨R₁, hR₁, hdy⟩ := hv.2.1.1 R hR
  have hdm : ∃ R' ∈ W, Dominates R R' := ⟨R₁, hR₁, hdy⟩
  obtain ⟨g, hg⟩ := hv.2.2.1 R hR
  have hg0 := ne_zero_of_pull_eq_spanIn_singleton hW hJst.1 hR₁ hdy hg
  obtain ⟨⟨a1, ha1, h1⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 hdm hg0 hg
  obtain ⟨⟨a2, ha2, h2⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 hdm ha1 h1
  obtain ⟨⟨a3, ha3, h3⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 hdm ha2 h2
  obtain ⟨⟨a4, ha4, h4⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 hdm ha3 h3
  obtain ⟨hI₀, hI₁⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 hdm ha4 h4
  have hN' : 0 < E.gluingExponent := E.mirrorGluingConstants.2.1
  have hNr : (0 : ℝ) < E.gluingExponent := by exact_mod_cast hN'
  refine ⟨fun h36 => ?_, fun h34 => ?_⟩
  · refine dominates_blowup_of_gluingIdeal_principal_of_negLogIdealNorm_lt hW hβ hN' hJ'0 hd₀ hn₀ hb.1 hb.2.1 hR₁ hdy w hc hI₀ ?_
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'0 _) hd₀, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'0]
    have e1 := (hval w).1
    have e2 := (E.mirrorGluingConstants.2.2.2.2 w).1
    have hm : (1 : ℝ) / 5 ≤ max 0 (19/5 - E.pairData.ψ w) := le_max_of_le_right (by linarith)
    have hC : (0 : ℝ) ≤ ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at e1 hC
    nlinarith
  · refine dominates_blowup_of_gluingIdeal_principal_of_negLogIdealNorm_lt hW hβ hN' hJ'1 hd₁ hn₁ hb.1 hb.2.1 hR₁ hdy w hc hI₁ ?_
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'1 _) hd₁, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'1]
    have e1 := (hval w).2
    have e2 := (E.mirrorGluingConstants.2.2.2.2 w).2
    have hm : (1 : ℝ) / 5 ≤ max 0 (E.pairData.ψ w - 16/5) := le_max_of_le_right (by linarith)
    have hC : (0 : ℝ) ≤ ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at e1 hC
    nlinarith

end Foliation.Curves.GlobalStep

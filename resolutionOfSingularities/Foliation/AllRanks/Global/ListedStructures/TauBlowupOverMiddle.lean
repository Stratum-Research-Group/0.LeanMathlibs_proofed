import Foliation.AllRanks.Global.ListedStructures.SecondStagePieces
import Foliation.AllRanks.Global.ListedStructures.BlowupStageAssembly
import Foliation.AllRanks.Global.JoinOfModels.GluingIdealFactorsInvertible

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section alg
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem powIdeal_eq_span_pow_of_eq_span {I : IdealSheaf k K} {R : Subalgebra k K} {g : K} (hI : I R = spanIn R {g}) (n : ℕ) :
    powIdeal I n R = spanIn R {g ^ n} := by
  show (((Submodule.span R (I R)) ^ n : Submodule R K) : Set K) = _
  rw [hI]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem mulIdeal_eq_span_mul_of_eq_span {I J : IdealSheaf k K} {R : Subalgebra k K} {h g : K} (hI : I R = spanIn R {h})
    (hJ : J R = spanIn R {g}) : mulIdeal I J R = spanIn R {h * g} := by
  rw [mulIdeal_eq_coe_span_mul, hI, hJ]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span, Set.singleton_mul_singleton]

end alg

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem pull_open_subspace_eq {U Y : Model k K} (hU : IsNormalVariety U) (hY : IsNormalVariety Y) (hUY : U ⊆ Y) {J : IdealSheaf k K}
    {R₁ R : Subalgebra k K} (hR₁ : R₁ ∈ U) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₁) (h : IsPrincipalAt (pullback Y J) R) :
    IsPrincipalAt (pullback U J) R := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [(ChartProperties.idealSheafAxioms k).pull_at (J := J) hU hR₁ hRl hd, ← (ChartProperties.idealSheafAxioms k).pull_at (J := J) hY (hUY hR₁) hRl hd]
  exact hg

theorem pull_add_eq_span_of_val_le {Y Sg : Model k K} (hY : IsNormalVariety Y) (hSg : IsNormalVariety Sg) (hSgY : LiesOver Sg Y)
    {I J : IdealSheaf k K} (hI : IsCoherentIdeal Y I) (hJ : IsCoherentIdeal Y J) {R : Subalgebra k K} (hR : R ∈ Sg) {g : K} (hg0 : g ≠ 0)
    (hg : pullback Y I R = spanIn R {g})
    (hle : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → idealNorm Y J w ≤ idealNorm Y I w) :
    pullback Y (addIdeal I J) R = spanIn R {g} := by
  have hIJ : IsCoherentIdeal Y (addIdeal I J) := ((ChartProperties.idealSheafAxioms k).ops hI hJ).2.1
  have hRp : IsPoint R := Seeing.isPoint_of_mem_isVariety hSg hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hSg hR
  obtain ⟨R₁, hR₁, hd⟩ := hSgY R hR
  apply Set.Subset.antisymm
  · rw [(ChartProperties.idealSheafAxioms k).pull_at (J := addIdeal I J) hY hR₁ hRl hd]
    obtain ⟨hsubR, -, T, hTf, hT0, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hY) hIJ hR₁
    unfold spanIn
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro x hx
    have hq : x / g ∈ R := by
      rw [(ChartProperties.valuativeCriterion k).mem hRp]
      intro w hwt hc
      have hc₁ : w.HasCenter R₁ := Seeing.centre_of_dominates hc hd
      have hcw : ∃ R' ∈ Y, w.HasCenter R' := ⟨R₁, hR₁, hc₁⟩
      have hTsub : T ⊆ R₁ := fun t ht => hsubR (by rw [hT]; exact Submodule.subset_span ht)
      have hTne : T.Nonempty := ⟨_, hT0.choose_spec.1⟩
      have hxle := ((ChartProperties.valuationPointAxioms k).norm hY hR₁ hc₁ hTf hTne hTsub hT).2 x hx
      have hmax := ((ChartProperties.valuationPointAxioms k).norm_ops hY hI hJ hcw).2.1
      have hgI : idealNorm Y I w = w.v g := Seeing.inorm_eq_v_generator hY hSg hSgY hI hR hc hg
      rw [hmax, max_eq_left (hle w hwt hc), hgI] at hxle
      rw [Seeing.pt_v_div w hwt x hg0]
      exact (div_le_one (Seeing.pt_v_pos w hwt hg0)).2 hxle
    have e : x = (x / g) * g := by field_simp
    exact GluingBlowupData.mem_spanIn_singleton.2 ⟨_, hq, e⟩
  · rw [← hg]
    intro x hx
    unfold pullback spanIn at hx ⊢
    exact (Submodule.span_mono (fun f hf => by
      obtain ⟨R₂, hR₂, hd₂, hf'⟩ := hf
      exact ⟨R₂, hR₂, hd₂, Submodule.subset_span (Or.inl hf')⟩)) hx

theorem pull_eq_span_of_add_eq_span {Y Sg : Model k K} (hY : IsNormalVariety Y) (hSg : IsNormalVariety Sg) (hSgY : LiesOver Sg Y)
    {I J : IdealSheaf k K} (hI : IsCoherentIdeal Y I) (hJ : IsCoherentIdeal Y J) {R : Subalgebra k K} (hR : R ∈ Sg) {g : K} (hg0 : g ≠ 0)
    (hg : pullback Y (addIdeal I J) R = spanIn R {g})
    (hle : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → idealNorm Y J w ≤ idealNorm Y I w) :
    pullback Y I R = spanIn R {g} := by
  have hIJ : IsCoherentIdeal Y (addIdeal I J) := ((ChartProperties.idealSheafAxioms k).ops hI hJ).2.1
  have hRp : IsPoint R := Seeing.isPoint_of_mem_isVariety hSg hR
  have hRN : IsNormal R := ((ChartProperties.subalgebraSpectrumProperties k).pt hRp).2.1
  have hPI : IsCoherentIdeal Sg (pullback Y I) := ((ChartProperties.idealSheafAxioms k).pull_idl hY (Seeing.isOpenIn_self hSg) hSgY hI).1
  obtain ⟨hPR, -, T, hTf, hT0, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hSg) hPI hR
  have hTsub : T ⊆ pullback Y I R := fun x hx => by rw [hT]; exact Submodule.subset_span hx
  have hTne : T.Nonempty := ⟨_, hT0.choose_spec.1⟩
  have hmono : pullback Y I R ⊆ pullback Y (addIdeal I J) R := by
    intro x hx
    unfold pullback spanIn at hx ⊢
    exact (Submodule.span_mono (fun f hf => by
      obtain ⟨R₁, hR₁, hd₁, hf'⟩ := hf
      exact ⟨R₁, hR₁, hd₁, Submodule.subset_span (Or.inl hf')⟩)) hx
  have key : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → ∃ t ∈ T, w.v g ≤ w.v t := by
    intro w hwt hc
    obtain ⟨R₁, hR₁, hd⟩ := hSgY R hR
    have hcw : ∃ R' ∈ Y, w.HasCenter R' := ⟨R₁, hR₁, Seeing.centre_of_dominates hc hd⟩
    obtain ⟨⟨t, htT, ht⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm hSg hR hc hTf hTne (hTsub.trans hPR) hT
    have hna : idealNorm Sg (pullback Y I) w = idealNorm Y I w := (ChartProperties.valuationPointAxioms k).norm_pull hY hSg hSgY hI ⟨R, hR, hc⟩
    have hng : idealNorm Y (addIdeal I J) w = w.v g := Seeing.inorm_eq_v_generator hY hSg hSgY hIJ hR hc hg
    have hmax := ((ChartProperties.valuationPointAxioms k).norm_ops hY hI hJ hcw).2.1
    refine ⟨t, htT, ?_⟩
    rw [← ht, hna, ← hng, hmax, max_eq_left (hle w hwt hc)]
  let T' : Set K := (fun x => x / g) '' T
  have hT'f : T'.Finite := hTf.image _
  have hT'0 : ∃ f ∈ T', f ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := hT0
    exact ⟨f / g, ⟨f, hf, rfl⟩, div_ne_zero hf0 hg0⟩
  have hT'R : T' ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    show x / g ∈ (R : Set K)
    have hx' : x ∈ spanIn R {g} := hg ▸ hmono (hTsub hx)
    unfold spanIn at hx'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx'
    obtain ⟨r, hr⟩ := hx'
    rw [← hr, Subalgebra.smul_def, smul_eq_mul]
    have : (r : K) * g / g = r := by field_simp
    rw [this]; exact r.2
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R T' := by
    rw [(ChartProperties.valuativeCriterion k).test hRp hT'f hT'0]
    intro w hwt hc
    obtain ⟨t, htT, hle'⟩ := key w hwt hc
    refine ⟨t / g, ⟨t, htT, rfl⟩, ?_⟩
    rw [w.one, Seeing.pt_v_div w hwt t hg0]
    exact (one_le_div (Seeing.pt_v_pos w hwt hg0)).2 hle'
  obtain ⟨-, n, hn⟩ := (ChartProperties.integralClosureAxioms k).sub hRN hT'R h1
  rw [one_pow] at hn
  have hmul : ∀ y ∈ Submodule.span R T', g * y ∈ Submodule.span R T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      have : g * (x' / g) = x' := by field_simp
      rw [this]; exact Submodule.subset_span hx'
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hx
  have hgT : g ∈ Submodule.span R T := by
    have := hmul 1 hn
    rwa [mul_one] at this
  apply Set.Subset.antisymm
  · rw [← hg]; exact hmono
  · rw [hT]
    show (Submodule.span R {g} : Set K) ⊆ (Submodule.span R T : Set K)
    exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.singleton_subset_iff.2 hgT))

theorem val_le_of_tube_val_le {W Y Sg U : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (hY : IsNormalVariety Y)
    (hYW : LiesOver Y W) (hSg : IsNormalVariety Sg) (hSgY : LiesOver Sg Y) (hUY : U ⊆ Y) {I J : IdealSheaf k K}
    (hI : IsCoherentIdeal Y I) (hJ : IsCoherentIdeal Y J) (hIoff : ∀ R₀ ∈ U, (1 : K) ∈ pullback W β R₀ → (1 : K) ∈ I R₀)
    (hval : ∀ w : AnalyticFrameLocus W β, ∀ R₀ ∈ U, w.pt.HasCenter R₀ → negLogIdealNorm Y I w.pt ≤ negLogIdealNorm Y J w.pt)
    {R R₀ : Subalgebra k K} (hR : R ∈ Sg) (hR₀ : R₀ ∈ U) (hd : Dominates R R₀)
    (w : SeminormPoint k K) (hwt : w.R = ⊤) (hc : w.HasCenter R) : idealNorm Y J w ≤ idealNorm Y I w := by
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hSg hR
  have hc₀ : w.HasCenter R₀ := Seeing.centre_of_dominates hc hd
  have hcw : ∃ R' ∈ Y, w.HasCenter R' := ⟨R₀, hUY hR₀, hc₀⟩
  have hJ1 : idealNorm Y J w ≤ 1 := ((ChartProperties.valuationPointAxioms k).norm_ops hY hJ hJ hcw).2.2.2.2.2.1
  have hJ0 : 0 ≤ idealNorm Y J w := ((ChartProperties.valuationPointAxioms k).norm_ops hY hJ hJ hcw).2.2.2.2.1
  have hIiff := ((ChartProperties.valuationPointAxioms k).norm_ops hY hI hI hcw).2.2.2.2.2.2 R₀ (hUY hR₀) hc₀
  obtain ⟨hsubR, -, T, hTf, hT0, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hY) hI (hUY hR₀)
  have hTsub : T ⊆ R₀ := fun t ht => hsubR (by rw [hT]; exact Submodule.subset_span ht)
  have hTne : T.Nonempty := ⟨_, hT0.choose_spec.1⟩
  have hle := ((ChartProperties.valuationPointAxioms k).norm hY (hUY hR₀) hc₀ hTf hTne hTsub hT).2
  have hapos : 0 < idealNorm Y I w := by
    obtain ⟨f₀, hf₀T, hf₀0⟩ := hT0
    exact lt_of_lt_of_le (Seeing.pt_v_pos w hwt hf₀0) (hle f₀ (by rw [hT]; exact Submodule.subset_span hf₀T))
  by_cases h1 : (1 : K) ∈ pullback W β R
  · have h1₀ : (1 : K) ∈ pullback W β R₀ := not_overB_of_dominates_of_over hW hβ hYW (hUY hR₀) hRl hd h1
    rw [hIiff.2 (hIoff R₀ hR₀ h1₀)]; exact hJ1
  · obtain ⟨w', hw', s, hs, hpow, hc'⟩ := Seeing.exists_isRpow_mem_analyticFrameSet_centre hW hβ (Seeing.over_trans hSgY hYW) hR h1 hwt hc
    let wl : AnalyticFrameLocus W β := ⟨w', hw'⟩
    have hv : negLogIdealNorm Y I w' ≤ negLogIdealNorm Y J w' := hval wl R₀ hR₀ (Seeing.centre_of_dominates hc' hd)
    have ea : idealNorm Y I w' = idealNorm Y I w ^ s := FrameOfVariety.inorm_isRpow hs hpow hY hI
    have eb : idealNorm Y J w' = idealNorm Y J w ^ s := FrameOfVariety.inorm_isRpow hs hpow hY hJ
    rcases hJ0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hapos.le
    · have ha' : 0 < idealNorm Y I w' := by rw [ea]; exact Real.rpow_pos_of_pos hapos s
      have hb' : 0 < idealNorm Y J w' := by rw [eb]; exact Real.rpow_pos_of_pos h0 s
      unfold negLogIdealNorm at hv
      have hlog : idealNorm Y J w' ≤ idealNorm Y I w' := (Real.log_le_log_iff hb' ha').1 (by linarith)
      rw [ea, eb] at hlog
      exact (Real.rpow_le_rpow_iff hJ0 hapos.le hs).1 hlog

end gen

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem tauBlowupMiddle_of (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) :
    TauBlowupAgreesBelowEight K F X π RC := by
  intro h11 hS ff S
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM₁⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  obtain ⟨oU, h13⟩ := blowupChoice_isOpenIn_le_eight_preimageModel_eq K F X π RC hβ h9 h11 hS S
  have hUY : effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion ⊆ S.second.first.upperRegion := oU.1
  rcases (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion).eq_empty_or_nonempty with hE | hNe
  · have hL : S.second.middlePreimage = ∅ := by
      rw [← h13, hE]; ext R; simp [preimageModel]
    refine ⟨?_, fun l R hR => ?_⟩
    · rw [hE, hL]; ext R; simp [preimageModel]
    · rw [hL] at hR; exact absurd hR (Set.notMem_empty R)
  have oUW : IsOpenSubspace (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) (normalizedBlowup ff.model S.second.first.ideal₁) := isOpenIn_trans' oU oY
  have hY₁v : IsNormalVariety S.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ oY (hNe.mono hUY)
  have hUv : IsNormalVariety (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) := isVarietyOfIsOpen k _ _ _ hW₁ oUW hNe
  have hOY : LiesOver S.second.first.upperRegion ff.model := fun R hR => hO₁ R (oY.1 hR)
  obtain ⟨hbI, -, -, hτI, -⟩ := blowupChoice_cutIdeals_isCoherentIdeal_isCosupportedIn K F X π RC hβ h9 hS S
  obtain ⟨hcI, hcC, hYY⟩ := S.blowupIdeal_spec
  have hbdI : IsCoherentIdeal S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) := ((ChartProperties.idealSheafAxioms k).ops hbI hbI).2.2.1 S.exponent

  have hss9 := seesPresentationStrongly_mono (S.second.first.seeψ₁ 9 nine_mem_thresholdLevels) (fun R (h : R ∈ S.second.first.upperRegion) => h.1.1)
  have hD4 := (cutOffIdealsExist k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM₁ oY S.second.first.ψ 9
    (S.second.first.pψ 9) (S.second.first.pψm 9) (S.second.first.ψ_N 9 nine_mem_thresholdLevels) hss9 (S.second.first.ψ_fn 9 nine_mem_thresholdLevels)).2 S.cutConstantNine S.cutConstantNine_pos
    S.dvd_cutConstantNine
  have hbv : ∀ w ∈ tube ff.model ff.β S.second.first.upperRegion,
      negLogIdealNorm S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) w.pt = (S.cutConstantNine : ℝ) * max 0 (((9 : ℚ) : ℝ) - S.second.first.ψ w) :=
    fun w hw => (hD4.2.2.1 w hw).2

  have hss8 := seesPresentationStrongly_mono (S.second.first.seeψ₁ 8 eight_mem_thresholdLevels) (fun R (h : R ∈ S.second.first.upperRegion) => h.1.1)
  have hneg := (strongSeeingNeg k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM₁ oY _ _
    (S.second.first.ψ_N 8 eight_mem_thresholdLevels) hss8).2
  have t8 := (strongSeeingSplits k K ff.model ff.β hW hβ' _ S.second.first.upperRegion hBM₁ oY _ _ hneg).2.2
  have hψ8 : ∀ w : AnalyticFrameLocus ff.model ff.β, ∀ R₀ ∈ effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion, w.pt.HasCenter R₀ →
      S.second.first.ψ w ≤ 8 ∧ w ∈ tube ff.model ff.β S.second.first.upperRegion := by
    intro w R₀ hR₀ hc
    have hw : w ∈ tube ff.model ff.β (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) := ⟨R₀, hR₀, hc⟩
    rw [t8] at hw
    refine ⟨?_, hw.1⟩
    have h2 : 0 ≤ (S.second.first.pψ 8).neg.toFun ff.model ff.β w := hw.2
    have hfn : (S.second.first.pψ 8).neg.toFun ff.model ff.β w = - (S.second.first.pψ 8).toFun ff.model ff.β w := by
      simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]; ring
    have e : (S.second.first.pψ 8).toFun ff.model ff.β w = S.second.first.ψ w - ((8 : ℚ) : ℝ) := by rw [S.second.first.ψ_fn 8 eight_mem_thresholdLevels]
    rw [hfn, e] at h2
    push_cast at h2; linarith

  have F : ∀ (Sg : Model k K), IsNormalVariety Sg → LiesOver Sg S.second.first.upperRegion → ∀ R ∈ Sg,
      ∀ R₀ ∈ effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion, Dominates R R₀ → ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R →
      idealNorm S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) w ≤ idealNorm S.second.first.upperRegion S.blowupIdeal w ∧
      ∀ l, idealNorm S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) w ≤ idealNorm S.second.first.upperRegion (pushforwardIdeal S.second S.blowupIdeal S.exponent l) w := by
    intro Sg hSg hSgY R hR R₀ hR₀ hd w hwt hc
    refine ⟨val_le_of_tube_val_le hW hβ' hY₁v hOY hSg hSgY hUY hcI hbI
      (fun R₁ hR₁ h1 => Seeing.one_mem_of_isCosupportedIn hY₁v hcI hcC (hUY hR₁) h1) ?_ hR hR₀ hd w hwt hc, fun l => ?_⟩
    · intro w' R₁ hR₁ hc'
      obtain ⟨h8, hwY⟩ := hψ8 w' R₁ hR₁ hc'
      have hcb := (S.val_le_cutConstantNine w' hwY).1
      rw [hbv w' hwY]
      have h1 : (1 : ℝ) ≤ max 0 (((9 : ℚ) : ℝ) - S.second.first.ψ w') := le_max_of_le_right (by push_cast; linarith)
      have hC0 : (0 : ℝ) ≤ S.cutConstantNine := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left h1 hC0
      linarith
    · refine val_le_of_tube_val_le hW hβ' hY₁v hOY hSg hSgY hUY (S.pushforwardIdealsGood_exponent l).1 hbdI
        (fun R₁ hR₁ h1 => Seeing.one_mem_of_isCosupportedIn hY₁v (S.pushforwardIdealsGood_exponent l).1 (S.pushforwardIdealsGood_exponent l).2.1 (hUY hR₁) h1) ?_ hR hR₀ hd w hwt hc
      intro w' R₁ hR₁ hc'
      obtain ⟨h8, hwY⟩ := hψ8 w' R₁ hR₁ hc'
      have hee := (S.val_le_cutConstantNine w' hwY).2 l
      have hcw : ∃ R' ∈ S.second.first.upperRegion, w'.pt.HasCenter R' := ⟨R₁, hUY hR₁, hc'⟩
      have hpw : negLogIdealNorm S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) w'.pt =
          (S.exponent : ℝ) * negLogIdealNorm S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) w'.pt := by
        unfold negLogIdealNorm
        rw [GluingDivisorData.inorm_powIdeal hY₁v hbI hcw S.exponent, Real.log_pow]; ring
      rw [hpw, hbv w' hwY]
      have h1 : (1 : ℝ) ≤ max 0 (((9 : ℚ) : ℝ) - S.second.first.ψ w') := le_max_of_le_right (by push_cast; linarith)
      have hC0 : (0 : ℝ) ≤ S.cutConstantNine := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ S.exponent := Nat.cast_nonneg _
      have hdc : (0 : ℝ) ≤ S.exponent * S.cutConstantNine := mul_nonneg hd0 hC0
      have := mul_le_mul_of_nonneg_left h1 hdc
      nlinarith

  have hYYv := (ChartProperties.normalizedBlowupChartDescription k).var hY₁v hcI
  have hLP1 : IsListedPiece ff S.second.upperPreimageAboveFive S.second.upperPreimageList := (h11 hS ff S.second).2.2.2.2.2.2.1
  have atYY : ∀ R ∈ S.second.upperPreimageAboveFive, ∀ R₀ ∈ effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion, Dominates R R₀ →
      ∃ g : K, g ≠ 0 ∧ pullback S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) R = spanIn R {g} ∧
        ∀ l, ∃ h : K, h ≠ 0 ∧ upperListIdeal S.second l R = spanIn R {h} ∧
          pullback S.second.first.upperRegion (addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)) R = spanIn R {h * g ^ S.exponent} := by
    intro R hR R₀ hR₀ hd
    have hRn : R ∈ normalizedBlowup S.second.first.upperRegion S.blowupIdeal := by rw [← hYY]; exact hR
    have hSgY : LiesOver (normalizedBlowup S.second.first.upperRegion S.blowupIdeal) S.second.first.upperRegion := hYYv.2.1.1
    obtain ⟨g, hg⟩ := hYYv.2.2.1 R hRn
    obtain ⟨R₁, hR₁, hd₁⟩ := hSgY R hRn
    have hg0 : g ≠ 0 := Seeing.pull_generator_ne_zero hY₁v hcI hR₁ hd₁ hg
    have hF := F _ hYYv.1 hSgY R hRn R₀ hR₀ hd
    refine ⟨g, hg0, pull_add_eq_span_of_val_le hY₁v hYYv.1 hSgY hcI hbI hRn hg0 hg (fun w hwt hc => (hF w hwt hc).1),
      fun l => ?_⟩
    obtain ⟨A, -, hRA, -, h, hh0, hAh⟩ := (hLP1.1.2 l).1 R hR
    have hΘ : upperListIdeal S.second l R = spanIn R {h} := hAh R hRA
    have hee : pullback S.second.first.upperRegion (pushforwardIdeal S.second S.blowupIdeal S.exponent l) R = spanIn R {h * g ^ S.exponent} := by
      rw [(S.pushforwardIdealsGood_exponent l).2.2.1 R hR]
      exact mulIdeal_eq_span_mul_of_eq_span hΘ (powIdeal_eq_span_pow_of_eq_span hg S.exponent)
    exact ⟨h, hh0, hΘ, pull_add_eq_span_of_val_le hY₁v hYYv.1 hSgY (S.pushforwardIdealsGood_exponent l).1 hbdI hRn (mul_ne_zero hh0 (pow_ne_zero _ hg0))
      hee (fun w hwt hc => (hF w hwt hc).2 l)⟩

  have hcU : IsCoherentIdeal (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.blowupIdeal := fun A hA hsp => hcI A hA (hsp.trans hUY)
  have hτU : IsCoherentIdeal (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal := fun A hA hsp => hτI A hA (hsp.trans hUY)
  have hresc := (ChartProperties.normalizedBlowupChartDescription k).res hY₁v hcI oU
  have hrest := (ChartProperties.normalizedBlowupChartDescription k).res hY₁v hτI oU
  have hYτv := (ChartProperties.normalizedBlowupChartDescription k).var hY₁v hτI
  have hEq : normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal =
      normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.blowupIdeal := by
    refine (ChartProperties.normalizedBlowupProperties k).eq_of hUv hτU hcU ?_ ?_
    · intro R hR
      rw [hresc.1] at hR
      obtain ⟨hRn, R₀, hR₀, hd⟩ := hR
      have hRY : R ∈ S.second.upperPreimageAboveFive := by rw [hYY]; exact hRn
      obtain ⟨g, hg0, hgcb, hl⟩ := atYY R hRY R₀ hR₀ hd
      have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hYYv.1 hRn
      refine pull_open_subspace_eq hUv hY₁v hUY hR₀ hRl hd ?_
      refine principal_pull_mulIdeal_of_dominates hY₁v (hUY hR₀) hRl hd ⟨g, hgcb⟩ ?_
      refine principal_pull_idealListProd hY₁v (hUY hR₀) hRl hd _ ?_
      intro I hI
      rw [List.mem_ofFn] at hI
      obtain ⟨l, rfl⟩ := hI
      obtain ⟨h, -, -, he⟩ := hl l
      exact ⟨_, he⟩
    · intro R hR
      rw [hrest.1] at hR
      obtain ⟨hRn, R₀, hR₀, hd⟩ := hR
      have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hYτv.1 hRn
      obtain ⟨R₁, hR₁, hd₁⟩ := hYτv.2.1.1 R hRn
      obtain ⟨g₀, hg₀⟩ := hYτv.2.2.1 R hRn
      have hg₀0 : g₀ ≠ 0 := Seeing.pull_generator_ne_zero hY₁v hτI hR₁ hd₁ hg₀
      rw [show S.tauIdeal = mulIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine))
        (idealListProd (List.ofFn fun l => addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent))) from rfl,
        ((ChartProperties.idealSheafAxioms k).pull_ops hY₁v hRl ⟨R₁, hR₁, hd₁⟩).1] at hg₀
      obtain ⟨a₀, ha₀, he₀⟩ :=
        principal_left_of_mulIdeal_principal hRl (spanIn_pull S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) R) hg₀0 hg₀
      have hF := F _ hYτv.1 hYτv.2.1.1 R hRn R₀ hR₀ hd
      exact pull_open_subspace_eq hUv hY₁v hUY hR₀ hRl hd
        ⟨a₀, pull_eq_span_of_add_eq_span hY₁v hYτv.1 hYτv.2.1.1 hcI hbI hRn ha₀ he₀ (fun w hwt hc => (hF w hwt hc).1)⟩
  refine ⟨?_, fun l R hR => ?_⟩
  · calc preimageModel S.tauBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion)
          = normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.tauIdeal := hrest.1.symm
      _ = normalizedBlowup (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) S.blowupIdeal := hEq
      _ = preimageModel S.second.upperPreimageAboveFive (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion) :=
          hresc.1.trans (congrArg (fun Z => preimageModel Z (effectiveLocus ff.model (S.second.first.pψ 8).neg S.second.first.upperRegion)) hYY.symm)
      _ = S.second.middlePreimage := h13
  · rw [← h13] at hR
    obtain ⟨hRY, R₀, hR₀, hd⟩ := hR
    obtain ⟨g, hg0, hgcb, hl⟩ := atYY R hRY R₀ hR₀ hd
    obtain ⟨h, hh0, hΘ, he⟩ := hl l
    have hRn : R ∈ normalizedBlowup S.second.first.upperRegion S.blowupIdeal := by rw [← hYY]; exact hRY
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hYYv.1 hRn
    obtain ⟨R₁, hR₁, hd₁⟩ := hYYv.2.1.1 R hRn
    have hpow : pullback S.second.first.upperRegion (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent) R = spanIn R {g ^ S.exponent} := by
      rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) (J := oneIdeal) hY₁v hRl ⟨R₁, hR₁, hd₁⟩).2.2 S.exponent]
      exact powIdeal_eq_span_pow_of_eq_span hgcb S.exponent
    unfold tauDivisor
    rw [cartierQuotient_eq_spanIn_div (mul_ne_zero hh0 (pow_ne_zero _ hg0)) (pow_ne_zero _ hg0) he hpow, hΘ,
      mul_div_assoc, div_self (pow_ne_zero _ hg0), mul_one]

end Main

end Foliation.AllRanks.Global.ListedStructures

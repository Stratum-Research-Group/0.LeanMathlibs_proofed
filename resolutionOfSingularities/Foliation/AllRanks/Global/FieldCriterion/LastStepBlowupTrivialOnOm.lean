import Foliation.AllRanks.Global.FieldCriterion.LastStepBlowupFromPreGood

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem one_mem_mulIdeal_of_one_mem {I J : IdealSheaf k L} {R : Subalgebra k L} (hI : (1 : L) ∈ I R) (hJ : (1 : L) ∈ J R) :
    (1 : L) ∈ mulIdeal I J R :=
  Submodule.subset_span ⟨1, hI, 1, hJ, (mul_one 1).symm⟩

theorem one_mem_powIdeal_of_one_mem {J : IdealSheaf k L} {R : Subalgebra k L} (h : (1 : L) ∈ J R) (n : ℕ) : (1 : L) ∈ powIdeal J n R := by
  have := Submodule.pow_mem_pow (Submodule.span R (J R)) (Submodule.subset_span h : (1 : L) ∈ Submodule.span R (J R)) n
  rw [one_pow] at this
  exact this

theorem le_of_dominates_of_le [Desingularization.PerfectBaseField k] {V : Model k L} (hV : IsNormalVariety V) {R R' R₀ : Subalgebra k L} (hR : R ∈ V)
    (hR₀ : R₀ ∈ V) (hl : IsLocalSubalgebra R') (hle : R ≤ R') (hd : Dominates R' R₀) : R ≤ R₀ := by
  obtain ⟨R₁, ⟨hR₁, hd1⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hl hle
  have hg := ((ChartProperties.normalVarietyProperties k).gen hV hR).1 hR₁
  have he : R₁ = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hV hg.1 hR₀ hl hd1 hd
  rw [← he]
  exact hg.2

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isDivisorZeroAt_of_le [Desingularization.PerfectBaseField k] {Y : Model k K} (hY : IsNormalVariety Y) {D : IdealSheaf k K} (hD : IsCartierOn Y D)
    {R R₀ : Subalgebra k K} (hR : R ∈ Y) (hR₀ : R₀ ∈ Y) (hle : R ≤ R₀) (hz : IsDivisorZeroAt D R) : IsDivisorZeroAt D R₀ := by
  obtain ⟨A, hA, hRA, hAY, h, -, hh⟩ := hD R hR
  have hAR : A ≤ R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).2.1
  have hR₀A : R₀ ∈ spec A := (ChartProperties.normalVarietyProperties k).chart_mem hY hAY hR₀ (le_trans hAR hle)
  unfold IsDivisorZeroAt at hz ⊢
  rw [hh R hRA] at hz
  rw [hh R₀ hR₀A]
  exact spanIn_eq_one_of_le hle hz

theorem mem_trivialLocus_of_le [CharZero k] (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {R R₀ : Subalgebra k K} (hR : R ∈ trivialLocus V af Mb)
    (hR₀ : R₀ ∈ V) (hle : R ≤ R₀) : R₀ ∈ trivialLocus V af Mb := by
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  have haf : IsCoherentIdeal V af := hD.2.1
  have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen K F X π ff hVo ⟨R₀, hR₀⟩
  have hRV : R ∈ V := hR.1.1
  have h1 : (1 : K) ∈ af R₀ := by
    rw [(ChartProperties.idealSheafAxioms k).gen hv haf hRV hR₀ hle]
    exact Submodule.subset_span hR.2
  have hA0 : af R₀ = spanIn R₀ {1} := eq_spanIn_one_of_one_mem ff hVo haf hR₀ h1
  have hAR : af R = spanIn R {1} := eq_spanIn_one_of_one_mem ff hVo haf hRV hR.2
  have hY : IsNormalVariety (normalizedBlowup V af) := ((ChartProperties.normalizedBlowupChartDescription k).var hv haf).1
  have hR₀Y : R₀ ∈ normalizedBlowup V af := ((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hR₀).2 ⟨1, hA0⟩
  have hRY : R ∈ normalizedBlowup V af := ((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hRV).2 ⟨1, hAR⟩
  refine ⟨⟨hR₀, ⟨1, one_ne_zero, hA0⟩, fun R'' hR'' hd c => ?_⟩, h1⟩
  have he : R'' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hY hR'' hR₀Y (isLocalSubalgebra_of_mem_variety hY hR'') (dominates_refl R'') hd
  rw [he]
  have hzR : IsDivisorZeroAt (Mb.divisor c) R := hR.1.2.2 R hRY (dominates_refl R) c
  exact isDivisorZeroAt_of_le K hY ((hD.2.2.2.1.2 c).1) hRY hR₀Y hle hzR

theorem resChain_eq_nbl_trivial_on_om0 (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ i ≤ S.length, ∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧
      (∀ R ∈ trivialLocus V af Mb, (1 : K) ∈ a R) ∧ S.coarseSpace i = normalizedBlowup V a := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  have haf : IsCoherentIdeal V af := hD.2.1
  have hafc : IsCosupportedIn V af (pullback ff.model ff.β) := hD.2.2.1
  have hchain := resChain_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  have h1p := hS.2.2.2.2.1
  intro i
  induction i with
  | zero => exact fun _ => ⟨af, haf, hafc, fun R hR => hR.2, hS.1⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, ha, hac, hat, hYa⟩ := ih (by omega)
    have hst : S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i (by omega)).2.2.1
    rcases V.eq_empty_or_nonempty with hV0 | hne
    · refine ⟨af, haf, hafc, fun R hR => hR.2, ?_⟩
      rw [hst, hYa, hV0, nbl_empty_left, nbl_empty_left, nbl_empty_left]
    have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen K F X π ff hVo hne
    have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i (by omega)).2.1
    have hcc := resIdeal_isCosupportedIn_overB K F X π h0 ff hβ hD hCP hS hNE i (by omega) (hchain i (by omega)).1
    rw [hYa] at hc hcc
    have hvY := (ChartProperties.normalizedBlowupChartDescription k).var hv ha
    have hY : IsNormalVariety (normalizedBlowup V a) := hvY.1
    have hover : LiesOver (normalizedBlowup V a) V := hvY.2.1.1
    have hYo : IsOpenSubspace (normalizedBlowup V a) (normalizedBlowup V a) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hY hR⟩
    have hVoo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
    have hoverW : LiesOver V ff.model := fun R' hR' => exists_dominated_mem_W K F X π ff hVo hR'
    have hπV : IsCoherentIdeal V (pullback ff.model ff.β) := ((ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety hVoo hoverW hβ).1
    obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hv ha hc
    obtain ⟨-, hnbl⟩ := hd₀ d₀ le_rfl
    have hPJ := (ChartProperties.idealSheafAxioms k).pull_idl hv hYo hover ha
    have hPC : IsCosupportedIn (normalizedBlowup V a) (pullback V a) (pullback V (pullback ff.model ff.β)) := hPJ.2.1 _ hac
    have hPI : IsCoherentIdeal (normalizedBlowup V a) (powIdeal (pullback V a) d₀) := ((ChartProperties.idealSheafAxioms k).ops hPJ.1 hPJ.1).2.2.1 d₀
    have hPCd : IsCosupportedIn (normalizedBlowup V a) (powIdeal (pullback V a) d₀) (pullback V (pullback ff.model ff.β)) :=
      ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPJ.1 hPJ.1 hPC).2.2.2.1 d₀
    have hcc' : IsCosupportedIn (normalizedBlowup V a) (S.coarseIdeal i) (pullback V (pullback ff.model ff.β)) := by
      intro R hR
      rw [(ChartProperties.idealSheafAxioms k).pull_pull ff.isNormalVariety hv hoverW (isLocalSubalgebra_of_mem_variety hY hR) (hover R hR)]
      exact hcc R hR
    have hMI : IsCoherentIdeal (normalizedBlowup V a) (mulIdeal (powIdeal (pullback V a) d₀) (S.coarseIdeal i)) := ((ChartProperties.idealSheafAxioms k).ops hPI hc).1
    have hMC : IsCosupportedIn (normalizedBlowup V a) (mulIdeal (powIdeal (pullback V a) d₀) (S.coarseIdeal i)) (pullback V (pullback ff.model ff.β)) :=
      ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPI hc hPCd).1 hcc'
    have hcg := (ChartProperties.closureExtensionProperties k) hv hY hMI
    refine ⟨extendByClosure (normalizedBlowup V a) (mulIdeal (powIdeal (pullback V a) d₀) (S.coarseIdeal i)), hcg.1, hcg.2.2.1 _ hπV hMC, ?_,
      by rw [hst, hYa, hnbl]⟩
    intro R hR
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_nbl hR'
    have hRl' : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_nbl hR'
    have hle0 : R ≤ R₀ := le_of_dominates_of_le hv hR.1.1 hR₀ hRl' hle hd
    have hR₀0 : R₀ ∈ trivialLocus V af Mb := mem_trivialLocus_of_le K F X π ff hD hR hR₀ hle0
    have h1a : (1 : K) ∈ a R₀ := by
      rw [(ChartProperties.idealSheafAxioms k).gen hv ha hR.1.1 hR₀ hle0]
      exact Submodule.subset_span (hat R hR)
    have h1p' : (1 : K) ∈ pullback V a R' := Submodule.subset_span ⟨R₀, hR₀, hd, h1a⟩
    have hR'i : R' ∈ S.coarseSpace i := by rw [hYa]; exact hR'
    have he : R' = R₀ := eq_of_dominates_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R₀ hR₀0.1 i (by omega) R' hR'i hd
    have h1c : (1 : K) ∈ S.coarseIdeal i R' := by
      rw [he]
      exact (mem_resolutionSequence_of_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R₀ hR₀0.1 i (by omega)).2 (by omega)
    exact one_mem_mulIdeal_of_one_mem (one_mem_powIdeal_of_one_mem h1p' d₀) h1c

theorem lastStepNormalizedBlowup_of_preGood (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hPG : InvariantIdeals.IsPreGood K F (pullback X π) (S.coarseSpace S.length)) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S := by
  obtain ⟨hO, hT, -⟩ := resLast_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  obtain ⟨a, ha, hac, hat, hYa⟩ := resChain_eq_nbl_trivial_on_om0 K F X π h0 ff hD hCP hS hNE S.length le_rfl
  exact ⟨⟨hO, hPG⟩, ⟨a, ha, hac, principal_on_om_of_eq_nbl K F X π h0 ff hD.2.1 hCP hS hNE ha hYa, hat, hYa⟩, hT,
    resolutionSequence_iso_over_invertibleLocus K F X π h0 ff hD.2.1 hCP hS hNE, pull_invertible_on_last_of_isResolutionOutput K F X π h0 hD.2.1 hCP hS⟩

end Foliation.AllRanks.Global.FieldCriterion

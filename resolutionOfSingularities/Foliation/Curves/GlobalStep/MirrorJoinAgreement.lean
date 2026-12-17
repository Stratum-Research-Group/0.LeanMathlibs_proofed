import Foliation.Curves.GlobalStep.PrincipalPairIdealsLocal

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

def IsIndexSwap (G G' : GluingPairData D X W β) : Prop :=
  G'.modelIdeal₀ = G.modelIdeal₁ ∧ G'.modelIdeal₁ = G.modelIdeal₀ ∧ G'.structureSpace₀ = G.structureSpace₁ ∧ G'.structureSpace₁ = G.structureSpace₀ ∧ G'.pχ = G.pχ

theorem isIndexSwap_symm {G G' : GluingPairData D X W β} (h : IsIndexSwap G G') : IsIndexSwap G' G :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.symm⟩

theorem isIndexSwap_of_isMirror {G G' : GluingPairData D X W β} (h : G.IsMirror G') : IsIndexSwap G G' :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isIndexSwap {G G' : GluingPairData D X W β} (h : IsIndexSwap G G') : G'.preimageChiNonnegPart₀ = G.preimageChiNonnegPart₁ ∧ G'.preimageChiNonnegPart₁ = G.preimageChiNonnegPart₀ := by
  obtain ⟨hJ0, hJ1, hV0, hV1, hpχ⟩ := h
  have hWJ : G'.normalizedBlowupMul = G.normalizedBlowupMul := by
    show normalizedBlowup W (mulIdeal G'.modelIdeal₀ G'.modelIdeal₁) = normalizedBlowup W (mulIdeal G.modelIdeal₀ G.modelIdeal₁)
    rw [hJ0, hJ1, idl_mulIdeal_comm]
  refine ⟨?_, ?_⟩
  · show preimageModel G'.normalizedBlowupMul (effectiveLocus W G'.pχ G'.structureSpace₀) = preimageModel G.normalizedBlowupMul (effectiveLocus W G.pχ G.structureSpace₁)
    rw [hWJ, hpχ, hV0]
  · show preimageModel G'.normalizedBlowupMul (effectiveLocus W G'.pχ G'.structureSpace₁) = preimageModel G.normalizedBlowupMul (effectiveLocus W G.pχ G.structureSpace₀)
    rw [hWJ, hpχ, hV1]

theorem mm_eq_deltaComparisonIdeal_of_mem_preimageChiNonnegPart₁ {G : GluingPairData D X W β} {m C : ℕ} {R : Subalgebra k K} (h : R ∈ G.preimageChiNonnegPart₁) :
    G.mergeIdeal m C R = deltaComparisonIdeal D X W β G.modelIdeal₀ G.modelIdeal₁ G.structureSpace₀ G.structureSpace₁ m C R := by
  simp only [GluingPairData.mergeIdeal, if_pos h]

end

theorem mm_principal_of_mirror_principal {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K}
    {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G G' : GluingBlowupData D X W β) (hs : IsIndexSwap G.pairData G'.pairData)
    {R₂ R'' : Subalgebra k K} (hR₂ : R₂ ∈ G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) (hLoc : IsLocalSubalgebra R'') (hN : IsNormal R'')
    (hd : Dominates R'' R₂) (hp : ∃ e, spanIn R'' (G'.pairData.mergeIdeal G'.cartierMult G'.betaExp R₂) = spanIn R'' {e}) :
    ∃ e, spanIn R'' (G.pairData.mergeIdeal G.cartierMult G.betaExp R₂) = spanIn R'' {e} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hJ₁ := G.pairData.isFrameSupportedIdeal_isStructure₁.1
  have hW₀v : IsNormalVariety (normalizedBlowup W G.pairData.modelIdeal₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  have hO₀ : LiesOver (normalizedBlowup W G.pairData.modelIdeal₀) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).2.1.1
  have hW₁v : IsNormalVariety (normalizedBlowup W G.pairData.modelIdeal₁) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₁.1).1
  have hWJv : IsNormalVariety G.pairData.normalizedBlowupMul := ((ChartProperties.normalizedBlowupChartDescription k).var hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ₀ hJ₁).1).1
  have hV₀W₀ : G.pairData.structureSpace₀ ⊆ normalizedBlowup W G.pairData.modelIdeal₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1
  have hV₁W₁ : G.pairData.structureSpace₁ ⊆ normalizedBlowup W G.pairData.modelIdeal₁ := G.pairData.isFrameSupportedIdeal_isStructure₁.2.2.1.1.1
  obtain ⟨hR₂WJ, R₀, hR₀χ, hd₀⟩ := hR₂.1
  obtain ⟨-, R₁, hR₁χ, hd₁⟩ := hR₂.2
  have hR₀ : R₀ ∈ G.pairData.structureSpace₀ := hR₀χ.1
  have hR₁ : R₁ ∈ G.pairData.structureSpace₁ := hR₁χ.1
  obtain ⟨w, -, hwc⟩ := (ChartProperties.valuativeCriterion k).ex (FrameOfVariety.isPoint_of_mem_isVariety hWJv hR₂WJ)
  have hu₀ : ∀ R ∈ G.pairData.structureSpace₀, Dominates R₂ R → R = R₀ := fun R hR hdR =>
    (ChartProperties.valuationPointAxioms k).cen_uniq hW₀v (hV₀W₀ hR) (hV₀W₀ hR₀) (FrameOfVariety.centre_of_dominates hwc hdR) (FrameOfVariety.centre_of_dominates hwc hd₀)
  have hu₁ : ∀ R ∈ G.pairData.structureSpace₁, Dominates R₂ R → R = R₁ := fun R hR hdR =>
    (ChartProperties.valuationPointAxioms k).cen_uniq hW₁v (hV₁W₁ hR) (hV₁W₁ hR₁) (FrameOfVariety.centre_of_dominates hwc hdR) (FrameOfVariety.centre_of_dominates hwc hd₁)
  have hLoc₂ : IsLocalSubalgebra R₂ := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hWJv hR₂WJ

  obtain ⟨g, hg⟩ := (G.pairData.seeβ₀.2 R₀ hR₀).1
  have hβR₂ : pullback W β R₂ = spanIn R₂ {g} := by
    have e1 := (ChartProperties.idealSheafAxioms k).pull_pull (J := β) hW hW₀v hO₀ hLoc₂ ⟨R₀, hV₀W₀ hR₀, hd₀⟩
    have e2 := (ChartProperties.idealSheafAxioms k).pull_at (J := pullback W β) hW₀v (hV₀W₀ hR₀) hLoc₂ hd₀
    rw [← e1, e2]
    have hg' : pullback W β R₀ = spanIn R₀ {g} := hg
    rw [hg', FrameOfVariety.spanIn_spanIn_of_le hd₀.1]
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨RW, hRW, hdW⟩ := hO₀ R₀ (hV₀W₀ hR₀)
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hβ hRW
    have hf : f ∈ pullback W β R₂ :=
      Submodule.subset_span ⟨RW, hRW, Seeing.dominates_trans hd₀ hdW, hT ▸ Submodule.subset_span hfT⟩
    rw [hβR₂] at hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
    rw [smul_zero] at hc
    exact hf0 hc.symm

  obtain ⟨hm₀, hE0, hE1⟩ := G.isDeltaCartierMultiple
  obtain ⟨hm₀', hE0', hE1'⟩ := G'.isDeltaCartierMultiple
  obtain ⟨hsJ0, hsJ1, hsV0, hsV1, hsχ⟩ := hs
  obtain ⟨G₀, hG₀⟩ := hE0 R₀ hR₀
  obtain ⟨G₁, hG₁⟩ := hE1 R₁ hR₁
  obtain ⟨H₁, hH₁⟩ := hE0' R₁ (hsV0 ▸ hR₁)
  obtain ⟨H₀, hH₀⟩ := hE1' R₀ (hsV1 ▸ hR₀)
  have hG₀' : IsDeltaLocalEquation D X (normalizedBlowup W G.pairData.modelIdeal₀) G.cartierMult R₀ G₀ := hG₀
  have hG₁' : IsDeltaLocalEquation D X (normalizedBlowup W G.pairData.modelIdeal₁) G.cartierMult R₁ G₁ := hG₁
  have hH₁' : IsDeltaLocalEquation D X (normalizedBlowup W G.pairData.modelIdeal₁) G'.cartierMult R₁ H₁ := by
    have h : IsDeltaLocalEquation D X (normalizedBlowup W G'.pairData.modelIdeal₀) G'.cartierMult R₁ H₁ := hH₁
    rwa [hsJ0] at h
  have hH₀' : IsDeltaLocalEquation D X (normalizedBlowup W G.pairData.modelIdeal₀) G'.cartierMult R₀ H₀ := by
    have h : IsDeltaLocalEquation D X (normalizedBlowup W G'.pairData.modelIdeal₁) G'.cartierMult R₀ H₀ := hH₀
    rwa [hsJ1] at h
  have hM₀ : IsPrincipalizingBlowupModel D X (normalizedBlowup W G.pairData.modelIdeal₀) := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF G.pairData.modelIdeal₀ hJ₀).1.1
  have hM₁ : IsPrincipalizingBlowupModel D X (normalizedBlowup W G.pairData.modelIdeal₁) := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF G.pairData.modelIdeal₁ hJ₁).1.1
  have hN₀ : IsNormal R₀ := ((ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hW₀v (hV₀W₀ hR₀))).2.1
  have hN₁ : IsNormal R₁ := ((ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hW₁v (hV₁W₁ hR₁))).2.1
  have LU := localEquationsDifferByUnit k K D X

  have hspan := spanIn_deltaComparisonIdeal_eq_pow_pair (C := G.betaExp) hd.1 hβR₂ hR₀ hd₀ hR₁ hd₁ hu₀ hu₁ hG₀' hG₁'
    (fun Gs h => isUnitIn_of_pow_of_normal hN₀ hm₀ (by rw [div_pow]; exact LU _ hX hM₀ R₀ (hV₀W₀ hR₀) _ _ _ _ hm₀ hm₀ h hG₀'))
    (fun Gs h => isUnitIn_of_pow_of_normal hN₁ hm₀ (by rw [div_pow]; exact LU _ hX hM₁ R₁ (hV₁W₁ hR₁) _ _ _ _ hm₀ hm₀ h hG₁'))
  have hspan' := spanIn_deltaComparisonIdeal_eq_pow_pair (C := G'.betaExp) (J₀ := G.pairData.modelIdeal₁) (J₁ := G.pairData.modelIdeal₀) (V₀ := G.pairData.structureSpace₁) (V₁ := G.pairData.structureSpace₀)
    hd.1 hβR₂ hR₁ hd₁ hR₀ hd₀ hu₁ hu₀ hH₁' hH₀'
    (fun Gs h => isUnitIn_of_pow_of_normal hN₁ hm₀' (by rw [div_pow]; exact LU _ hX hM₁ R₁ (hV₁W₁ hR₁) _ _ _ _ hm₀' hm₀' h hH₁'))
    (fun Gs h => isUnitIn_of_pow_of_normal hN₀ hm₀' (by rw [div_pow]; exact LU _ hX hM₀ R₀ (hV₀W₀ hR₀) _ _ _ _ hm₀' hm₀' h hH₀'))
  have hmm : G.pairData.mergeIdeal G.cartierMult G.betaExp R₂ = deltaComparisonIdeal D X W β G.pairData.modelIdeal₀ G.pairData.modelIdeal₁ G.pairData.structureSpace₀ G.pairData.structureSpace₁ G.cartierMult G.betaExp R₂ := mm_eq_deltaComparisonIdeal_of_mem_preimageChiNonnegPart₁ hR₂.2
  have hR₂' : R₂ ∈ G'.pairData.preimageChiNonnegPart₁ := by
    rw [(preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isIndexSwap (G := G.pairData) (G' := G'.pairData) ⟨hsJ0, hsJ1, hsV0, hsV1, by assumption⟩).2]; exact hR₂.1
  have hmm' : G'.pairData.mergeIdeal G'.cartierMult G'.betaExp R₂ =
      deltaComparisonIdeal D X W β G.pairData.modelIdeal₁ G.pairData.modelIdeal₀ G.pairData.structureSpace₁ G.pairData.structureSpace₀ G'.cartierMult G'.betaExp R₂ := by
    rw [mm_eq_deltaComparisonIdeal_of_mem_preimageChiNonnegPart₁ hR₂', hsJ0, hsJ1, hsV0, hsV1]
  rw [hmm, hspan]
  rw [hmm', hspan'] at hp
  have e₀ := LU _ hX hM₀ R₀ (hV₀W₀ hR₀) _ _ _ _ hm₀ hm₀' hG₀' hH₀'
  have e₁ := LU _ hX hM₁ R₁ (hV₁W₁ hR₁) _ _ _ _ hm₀ hm₀' hG₁' hH₁'
  have hle₀ : R₀ ≤ R'' := hd₀.1.trans hd.1
  have hle₁ : R₁ ≤ R'' := hd₁.1.trans hd.1
  refine spanIn_pair_principal_of_unit_relation hLoc hN hm₀ hm₀'
    (isUnitIn_mul_of_isUnitIn' (isUnitIn_of_le_of_isUnitIn hle₁ e₁) (isUnitIn_inv_of_isUnitIn (isUnitIn_of_le_of_isUnitIn hle₀ e₀))) ?_ (pow_ne_zero _ hg0) hp
  have a0 : G₀ ≠ 0 := hG₀'.1
  have a1 : G₁ ≠ 0 := hG₁'.1
  have b0 : H₀ ≠ 0 := hH₀'.1
  have b1 : H₁ ≠ 0 := hH₁'.1
  rw [div_pow, div_pow]
  field_simp

theorem mergeBlowup_over_overlap_subset_mirror {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G G' : GluingBlowupData D X W β)
    (hs : IsIndexSwap G.pairData G'.pairData) :
    preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) ⊆ preimageModel G'.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hWJv : IsNormalVariety G.pairData.normalizedBlowupMul := ((ChartProperties.normalizedBlowupChartDescription k).var hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW G.pairData.isFrameSupportedIdeal_isStructure₀.1 G.pairData.isFrameSupportedIdeal_isStructure₁.1).1).1
  have hP := preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isIndexSwap hs
  rintro R' ⟨hR'V, R₀', hR₀'P, hdom'⟩
  have hR'V' := hR'V
  obtain ⟨R, hRP, j, hj, hj0, B, hB, hR'B, hdom⟩ := hR'V

  obtain ⟨J01, hJ01, hW01⟩ := G.mergeBlowupPreGoodInModel.1
  have hW01v : IsNormalVariety G.mergeModel := hW01 ▸ ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ01.1).1
  have hR'W01 : R' ∈ G.mergeModel := G.mergeBlowupPreGoodInModel.2.1.1 hR'V'
  obtain ⟨w, -, hwc⟩ := (ChartProperties.valuativeCriterion k).ex (FrameOfVariety.isPoint_of_mem_isVariety hW01v hR'W01)
  have hRR : R = R₀' := (ChartProperties.valuationPointAxioms k).cen_uniq hWJv hRP.1 hR₀'P.1.1 (FrameOfVariety.centre_of_dominates hwc hdom)
    (FrameOfVariety.centre_of_dominates hwc hdom')
  subst hRR

  obtain ⟨A, hA, hRA, hAsub⟩ := G.preimageOpenAndAgreeOverB.2.1.2 R hR₀'P
  have hSv : IsNormalVariety (spec A) := (ChartProperties.normalVarietyProperties k).spec_var hA
  have hAsub' : spec A ⊆ G'.pairData.preimageChiNonnegPart₀ ∩ G'.pairData.preimageChiNonnegPart₁ := by rw [hP.1, hP.2, Set.inter_comm]; exact hAsub
  have hI : IsCoherentIdeal (spec A) (G.pairData.mergeIdeal G.cartierMult G.betaExp) := fun A' hA' hsub =>
    G.mergeIdealCosuppOverB.1 A' hA' (hsub.trans (hAsub.trans Set.inter_subset_left))
  have hI' : IsCoherentIdeal (spec A) (G'.pairData.mergeIdeal G'.cartierMult G'.betaExp) := fun A' hA' hsub =>
    G'.mergeIdealCosuppOverB.1 A' hA' (hsub.trans (hAsub'.trans Set.inter_subset_left))
  have hgen : ∀ H H' : GluingBlowupData D X W β, IsIndexSwap H.pairData H'.pairData → spec A ⊆ H.pairData.preimageChiNonnegPart₀ ∩ H.pairData.preimageChiNonnegPart₁ →
      IsCoherentIdeal (spec A) (H'.pairData.mergeIdeal H'.cartierMult H'.betaExp) →
      ∀ R'' ∈ normalizedBlowup (spec A) (H'.pairData.mergeIdeal H'.cartierMult H'.betaExp), IsPrincipalAt (pullback (spec A) (H.pairData.mergeIdeal H.cartierMult H.betaExp)) R'' := by
    intro H H' hs' hsub hI'' R'' hR''
    have hv := (ChartProperties.normalizedBlowupChartDescription k).var hSv hI''
    have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hv.1 hR'')
    obtain ⟨e, he⟩ := hv.2.2.1 R'' hR''
    obtain ⟨R₂, hR₂A, -, -, -, -, -, -, hd₂⟩ := hR''
    rw [(ChartProperties.idealSheafAxioms k).pull_at hSv hR₂A hb.1 hd₂] at he
    obtain ⟨e', he'⟩ := mm_principal_of_mirror_principal hX hF H H' hs' (hsub hR₂A) hb.1 hb.2.1 hd₂ ⟨e, he⟩
    exact ⟨e', by rw [(ChartProperties.idealSheafAxioms k).pull_at hSv hR₂A hb.1 hd₂]; exact he'⟩
  have heq : normalizedBlowup (spec A) (G.pairData.mergeIdeal G.cartierMult G.betaExp) = normalizedBlowup (spec A) (G'.pairData.mergeIdeal G'.cartierMult G'.betaExp) :=
    (ChartProperties.normalizedBlowupProperties k).eq_of hSv hI hI' (hgen G G' hs hAsub hI') (hgen G' G (isIndexSwap_symm hs) hAsub' hI)
  have hmem : R' ∈ normalizedBlowup (spec A) (G.pairData.mergeIdeal G.cartierMult G.betaExp) := ⟨R, hRA, j, hj, hj0, B, hB, hR'B, hdom⟩
  rw [heq] at hmem
  obtain ⟨R₂, hR₂A, j', hj', hj0', B', hB', hR'B', hd₂⟩ := hmem
  exact ⟨⟨R₂, hAsub'.trans Set.inter_subset_left hR₂A, j', hj', hj0', B', hB', hR'B', hd₂⟩, R₂, hAsub hR₂A, hd₂⟩

end

theorem mergeBlowup_over_overlap_eq_mirror {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G G' : GluingBlowupData D X W β)
    (h : G.pairData.IsMirror G'.pairData) :
    preimageModel G.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) = preimageModel G'.mergeBlowup (G.pairData.preimageChiNonnegPart₀ ∩ G.pairData.preimageChiNonnegPart₁) := by
  have hs := isIndexSwap_of_isMirror h
  have hP := preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isIndexSwap hs
  apply Set.Subset.antisymm (mergeBlowup_over_overlap_subset_mirror hX hF G G' hs)
  have h2 := mergeBlowup_over_overlap_subset_mirror hX hF G' G (isIndexSwap_symm hs)
  rwa [hP.1, hP.2, Set.inter_comm] at h2

theorem mirrorDataExist : MirrorDataExist.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  refine ⟨exists_isMirror k K D X W β hX hF, fun G G' h => ⟨(preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isMirror h).1, (preimageChiNonnegPart₀_preimageChiNonnegPart₁_eq_of_isMirror h).2, mergeBlowup_over_overlap_eq_mirror hX hF G G' h,
    tube_mergeBlowup_over_overlap_eq_chi_nonneg k K D X W β hX hF G⟩⟩

end Foliation.Curves.GlobalStep

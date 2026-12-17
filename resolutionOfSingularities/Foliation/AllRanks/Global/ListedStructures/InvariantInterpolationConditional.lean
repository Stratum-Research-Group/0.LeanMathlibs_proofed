import Foliation.AllRanks.Global.ListedStructures.InterpolationIdealInvertibility

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def InterpolationIdealInvariant : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (ψ : AnalyticFrameLocus ff.model ff.β → ℝ) (q : ℚ)
    (p p' : IdealQuotientPresentation k K) (c : IdealSheaf k K) (C : ℕ),
    ff.residualLocus.Nonempty → IsListedPiece ff V La →
    p'.N = p.N → SeesPresentationStrongly ff.model ff.β V p p' → p.toFun ff.model ff.β = (fun w => ψ w - q) →
    IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) → InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    0 < C → p.N ∣ C →
      InvariantIdeals.IsInvariantIdeal K F (pullback X π) V (addIdeal c (cutOffIdealPos ff.model p p' C))

theorem invariantInterpolation_of_interpolationIdealInvariant (hβI : FrameReducedIdealIsIdeal.{u}) (h3a : NormalizedBlowupOfListedPiece K F X π)
    (hinv : InterpolationIdealInvariant K F X π) : InvariantInterpolation K F X π := by
  intro hS ff V La ψ q p p' p1 p1' c C hB hLP hpN hss hpfn hp1N hss1 hp1fn hIc hCc hInv hC hCd hCge
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨W', hW'⟩ := hLP.1.1
  obtain ⟨hW'B, hVo, -⟩ := hW'.1 hB
  obtain ⟨hW'v, hW'm⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW hW'B
  obtain ⟨-, hD4⟩ := cutOffIdealsExist k K ff.model ff.β hW hβ W' V hW'B hVo ψ q p p' hpN hss hpfn
  obtain ⟨⟨hbI, -, -⟩, -, hbv, hbO, -⟩ := hD4 C hC hCd
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVo.2⟩
  have hIJ := ((ChartProperties.idealSheafAxioms k).ops hIc hbI).2.1
  have hCJ := ((ChartProperties.idealSheafAxioms k).ops_cos hVV hIc hbI hCc).2.1
  obtain ⟨hLPJ, -, htube, -⟩ := h3a hS ff V La _ hB hLP hIJ hCJ
    (hinv hS ff V La ψ q p p' c C hB hLP hpN hss hpfn hIc hCc hInv hC hCd)
  have hVO : LiesOver V ff.model := fun R' hR' => hW'm.1 R' (hVo.1 hR')

  have hneg : SeesPresentation ff.model ff.β V p.neg :=
    ⟨⟨hss.1.1.2.1, hss.1.1.1, hss.1.1.2.2⟩, fun R hR => ⟨(hss.1.2 R hR).2, (hss.1.2 R hR).1⟩⟩
  have hprJ : ∀ R ∈ effectiveLocus ff.model p.neg V, IsPrincipalAt (addIdeal c (cutOffIdealPos ff.model p p' C)) R := by
    intro R hR
    refine ⟨1, ?_⟩
    have hcR : c R ⊆ R := ((ChartProperties.idealSheafAxioms k).at_pt hVV hIc hR.1).1
    show spanIn R (c R ∪ cutOffIdealPos ff.model p p' C R) = spanIn R {1}
    rw [hbO R hR]
    exact spanIn_eq_spanIn_one_of_between (Set.union_subset hcR subset_rfl) Set.subset_union_right
  have h3 : preimageModel (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) (effectiveLocus ff.model p.neg V) = effectiveLocus ff.model p.neg V := by
    ext R
    constructor
    · rintro ⟨hR, R₀, hR₀, hd⟩
      have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo ⟨R₀, hR₀.1⟩
      have hnb := (ChartProperties.normalizedBlowupChartDescription k).var hVv hIJ
      have hR₀n : R₀ ∈ normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C)) :=
        ((ChartProperties.normalizedBlowupChartDescription k).of_princ hVv hIJ hR₀.1).2 (hprJ R₀ hR₀)
      have := (ChartProperties.normalVarietyProperties k).dom_eq hnb.1 hR hR₀n (Seeing.isLocalSubalgebra_of_mem_isVariety hnb.1 hR) ⟨le_rfl, subset_rfl⟩ hd
      rw [this]
      exact hR₀
    · intro hR
      have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo ⟨R, hR.1⟩
      exact ⟨((ChartProperties.normalizedBlowupChartDescription k).of_princ hVv hIJ hR.1).2 (hprJ R hR), R, hR, ⟨le_rfl, subset_rfl⟩⟩

  have t7 := (strongSeeingSplits k K ff.model ff.β hW hβ W' V hW'B hVo p1 p1' hss1).2.2
  have h4 : preimageModel (normalizedBlowup V (addIdeal c (cutOffIdealPos ff.model p p' C))) (effectiveLocus ff.model p1 V) =
      preimageModel (normalizedBlowup V c) (effectiveLocus ff.model p1 V) := by
    rcases (effectiveLocus ff.model p1 V).eq_empty_or_nonempty with h0 | ⟨R₁, hR₁⟩
    · rw [h0]
      ext R
      simp [preimageModel]
    have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo ⟨R₁, hR₁.1⟩
    have hO1' : IsOpenSubspace (effectiveLocus ff.model p1 V) W' := GluingBlowupData.isOpenIn_posPart hW hW'v hW'm.1 hVo hss1.1
    have hO1 : IsOpenSubspace (effectiveLocus ff.model p1 V) V := ⟨fun R hR => hR.1, hO1'.2⟩
    have hV1v : IsNormalVariety (effectiveLocus ff.model p1 V) := GluingBlowupData.isVariety_of_isOpenIn hW'v hO1' ⟨R₁, hR₁⟩
    have e1 := ((ChartProperties.normalizedBlowupChartDescription k).res hVv hIJ hO1).1
    have e2 := ((ChartProperties.normalizedBlowupChartDescription k).res hVv hIc hO1).1
    have hIJ1 : IsCoherentIdeal (effectiveLocus ff.model p1 V) (addIdeal c (cutOffIdealPos ff.model p p' C)) :=
      fun A hA hAV => hIJ A hA (hAV.trans hO1.1)
    have hIc1 : IsCoherentIdeal (effectiveLocus ff.model p1 V) c := fun A hA hAV => hIc A hA (hAV.trans hO1.1)
    have hicl : ∀ R ∈ effectiveLocus ff.model p1 V,
        Desingularization.LogRegularModels.integralClosureIdeal R (addIdeal c (cutOffIdealPos ff.model p p' C) R) = Desingularization.LogRegularModels.integralClosureIdeal R (c R) := by
      intro R hR
      have hRV : R ∈ V := hR.1
      have hRp : IsPoint R := Seeing.isPoint_of_mem_isVariety hVv hRV
      obtain ⟨hcR, -, T, hTf, hT0, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hIc hRV
      obtain ⟨hbR, -, Tb, hTbf, hTb0, hTb⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hbI hRV
      have hTsub : T ⊆ c R := fun x hx => by rw [hT]; exact Submodule.subset_span hx
      have hTbsub : Tb ⊆ cutOffIdealPos ff.model p p' C R := fun x hx => by rw [hTb]; exact Submodule.subset_span hx
      have hTne : T.Nonempty := ⟨_, hT0.choose_spec.1⟩
      have hTbne : Tb.Nonempty := ⟨_, hTb0.choose_spec.1⟩
      have key : ∀ f ∈ cutOffIdealPos ff.model p p' C R, f ∈ Desingularization.LogRegularModels.integralClosureIdeal R T := by
        intro f hf
        rw [(ChartProperties.valuativeCriterion k).test hRp hTf hT0]
        intro w hwt hc
        have hcV : ∃ R' ∈ V, w.HasCenter R' := ⟨R, hRV, hc⟩
        have hnc := (ChartProperties.valuationPointAxioms k).norm hVv hRV hc hTf hTne (hTsub.trans hcR) hT
        obtain ⟨t, htT, ht⟩ := hnc.1
        have hfb : w.v f ≤ idealNorm V (cutOffIdealPos ff.model p p' C) w :=
          ((ChartProperties.valuationPointAxioms k).norm hVv hRV hc hTbf hTbne (hTbsub.trans hbR) hTb).2 f hf
        have hbb1 : idealNorm V (cutOffIdealPos ff.model p p' C) w ≤ 1 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hbI hbI hcV).2.2.2.2.2.1
        have hbb0 : 0 ≤ idealNorm V (cutOffIdealPos ff.model p p' C) w := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hbI hbI hcV).2.2.2.2.1
        have hapos : 0 < idealNorm V c w := by
          obtain ⟨f₀, hf₀T, hf₀0⟩ := hT0
          exact lt_of_lt_of_le (Seeing.pt_v_pos w hwt hf₀0) (hnc.2 f₀ (hTsub hf₀T))
        have hba : idealNorm V (cutOffIdealPos ff.model p p' C) w ≤ idealNorm V c w := by
          by_cases h1 : (1 : K) ∈ pullback ff.model ff.β R
          ·
            have h1c : (1 : K) ∈ c R := Seeing.one_mem_of_isCosupportedIn hVv hIc hCc hRV h1
            have := hnc.2 1 h1c
            rw [w.one] at this
            linarith
          ·
            obtain ⟨w', hw', s, hs, hpow, hc'⟩ := Seeing.exists_isRpow_mem_analyticFrameSet_centre hW hβ hVO hRV h1 hwt hc
            let wl : AnalyticFrameLocus ff.model ff.β := ⟨w', hw'⟩
            have hwlV : wl ∈ tube ff.model ff.β V := ⟨R, hRV, hc'⟩
            have hwlP : wl ∈ tube ff.model ff.β (effectiveLocus ff.model p1 V) := ⟨R, hR, hc'⟩
            rw [t7] at hwlP
            have hp1 : 0 ≤ p1.toFun ff.model ff.β wl := hwlP.2
            rw [hp1fn] at hp1
            have hψ : (q : ℝ) + 1 ≤ ψ wl := by push_cast at hp1; linarith
            have hbval := (hbv wl hwlV).1
            have hcval := hCge wl hwlV
            have hCle : (C : ℝ) ≤ (C : ℝ) * max 0 (ψ wl - q) := by
              have : (1 : ℝ) ≤ max 0 (ψ wl - q) := le_max_of_le_right (by linarith)
              have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
              nlinarith
            have hw_le : negLogIdealNorm V c w' ≤ negLogIdealNorm V (cutOffIdealPos ff.model p p' C) w' := by
              show negLogIdealNorm V c wl.pt ≤ negLogIdealNorm V (cutOffIdealPos ff.model p p' C) wl.pt
              rw [hbval]; linarith
            have ec : idealNorm V c w' = idealNorm V c w ^ s := FrameOfVariety.inorm_isRpow hs hpow hVv hIc
            have eb : idealNorm V (cutOffIdealPos ff.model p p' C) w' = idealNorm V (cutOffIdealPos ff.model p p' C) w ^ s :=
              FrameOfVariety.inorm_isRpow hs hpow hVv hbI
            rcases hbb0.eq_or_lt with h0 | h0
            · rw [← h0]; exact hapos.le
            · have hc'' : 0 < idealNorm V c w' := by rw [ec]; exact Real.rpow_pos_of_pos hapos s
              have hb' : 0 < idealNorm V (cutOffIdealPos ff.model p p' C) w' := by rw [eb]; exact Real.rpow_pos_of_pos h0 s
              unfold negLogIdealNorm at hw_le
              have hlog : idealNorm V (cutOffIdealPos ff.model p p' C) w' ≤ idealNorm V c w' :=
                (Real.log_le_log_iff hb' hc'').1 (by linarith)
              rw [ec, eb] at hlog
              exact (Real.rpow_le_rpow_iff hbb0 hapos.le hs).1 hlog
        exact ⟨t, htT, by rw [← ht]; linarith⟩
      have hcI : c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (c R) := fun x hx => (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx)
      have hbI' : cutOffIdealPos ff.model p p' C R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (c R) := by
        intro f hf
        have := key f hf
        rw [hT, (ChartProperties.integralClosureAxioms k).span.2.1]
        exact this
      show Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (c R ∪ cutOffIdealPos ff.model p p' C R)) = Desingularization.LogRegularModels.integralClosureIdeal R (c R)
      rw [(ChartProperties.integralClosureAxioms k).span.2.1]
      apply Set.Subset.antisymm
      · exact (ChartProperties.integralClosureAxioms k).mono le_rfl (Set.union_subset hcI hbI')
      · exact (ChartProperties.integralClosureAxioms k).mono le_rfl (fun x hx => (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span (Or.inl hx)))
    have e3 := (ChartProperties.normalizedBlowupProperties k).icl hV1v hIJ1 hIc1 hicl
    exact e1.symm.trans (e3.trans e2)
  exact ⟨hLPJ, htube, h3, h4⟩

end Foliation.AllRanks.Global.ListedStructures

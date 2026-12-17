import Foliation.AllRanks.Global.FieldCriterion.KummerChartGoodnessBridge
import Foliation.Compat.Algebra.BoundaryComponentValuation

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isNormalizedBlowupModel_of_isFrameBlowupModel (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) (hB : ff.residualLocus.Nonempty) {W' : Model k K}
    (hBM : IsFrameBlowupModel ff.model ff.β W') : IsNormalizedBlowupModel X π W' := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := h0.2.2.2.2.2.2.1
  obtain ⟨J0, hJ0, hJ0c, hWeq, hWpr⟩ := ff.isNormalizedBlowupModel
  obtain ⟨J, ⟨hJ, hJc⟩, rfl⟩ := hBM
  have hFr := ((EtaleSpreading.badLocusClosedInCentre K F X π) h0 ff).2.2.2.2 hB
  have hβZ : IsCosupportedIn ff.model ff.β (pullback X π) := hFr.2.2.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety

  have hJZ : IsCosupportedIn ff.model J (pullback X π) := by
    intro R hR f hf
    obtain ⟨hfR, n, hn⟩ := hβZ R hR hf
    have h2 : f ^ n ∈ radical R (J R) := ToricResolution.MonomialGenerators.spanIn_subset_radical (hJc R hR) hn
    obtain ⟨-, m, hm⟩ := h2
    exact ⟨hfR, n * m, by rw [pow_mul]; exact hm⟩
  have hvN := (ChartProperties.normalizedBlowupChartDescription k).var hX hJ0
  rw [hWeq] at hJ hJZ hW ⊢
  have hY : IsNormalVariety (normalizedBlowup X J0) := hvN.1
  have hover : LiesOver (normalizedBlowup X J0) X := hvN.2.1.1
  have hYo : IsOpenSubspace (normalizedBlowup X J0) (normalizedBlowup X J0) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hY hR⟩
  obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hX hJ0 hJ
  obtain ⟨-, hnbl⟩ := hd₀ d₀ le_rfl
  have hPJ := (ChartProperties.idealSheafAxioms k).pull_idl hX hYo hover hJ0
  have hPC : IsCosupportedIn (normalizedBlowup X J0) (pullback X J0) (pullback X π) := hPJ.2.1 π hJ0c
  have hPI : IsCoherentIdeal (normalizedBlowup X J0) (powIdeal (pullback X J0) d₀) := ((ChartProperties.idealSheafAxioms k).ops hPJ.1 hPJ.1).2.2.1 d₀
  have hPCd : IsCosupportedIn (normalizedBlowup X J0) (powIdeal (pullback X J0) d₀) (pullback X π) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPJ.1 hPJ.1 hPC).2.2.2.1 d₀
  have hMI : IsCoherentIdeal (normalizedBlowup X J0) (mulIdeal (powIdeal (pullback X J0) d₀) J) := ((ChartProperties.idealSheafAxioms k).ops hPI hJ).1
  have hMC : IsCosupportedIn (normalizedBlowup X J0) (mulIdeal (powIdeal (pullback X J0) d₀) J) (pullback X π) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPI hJ hPCd).1 hJZ
  have hcg := (ChartProperties.closureExtensionProperties k) hX hY hMI
  refine ⟨extendByClosure (normalizedBlowup X J0) (mulIdeal (powIdeal (pullback X J0) d₀) J), hcg.1, hcg.2.2.1 π hπ hMC, hnbl.symm, ?_⟩
  intro R hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR
  have hR₀W : R₀ ∈ ff.model := by rw [hWeq]; exact hR₀
  obtain ⟨g, hg0, hg⟩ := hWpr R₀ hR₀W
  have hlocR : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_nbl' hR
  have h1 : pullback (normalizedBlowup X J0) (pullback X π) R = pullback X π R :=
    (ChartProperties.idealSheafAxioms k).pull_pull hX hY hover hlocR ⟨R₀, hR₀, hd⟩
  have h2 : pullback (normalizedBlowup X J0) (pullback X π) R = spanIn R (pullback X π R₀) := (ChartProperties.idealSheafAxioms k).pull_at hY hR₀ hlocR hd
  refine ⟨g, hg0, ?_⟩
  rw [← h1, h2, hg]
  exact spanIn_spanIn_of_le' hd.1 {g}

theorem exists_isNormalizedBlowupModel_isOpenIn_of_isFrameOpen (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {U : Model k K}
    (hU : ff.IsFrameOpen U) : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace U W := by
  obtain ⟨W', h1, h2⟩ := hU
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · obtain ⟨-, hUo⟩ := h2 hB
    exact ⟨ff.model, ff.isNormalizedBlowupModel, isOpenIn_trans' hUo ff.isOpenIn_adaptedNbhd⟩
  · obtain ⟨hBM, hUo, -⟩ := h1 hB
    exact ⟨W', isNormalizedBlowupModel_of_isFrameBlowupModel K F X π h0 ff hB hBM, hUo⟩

theorem isCoveredPair_of_isKummerChartSystem_of_smooth_of_cover (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hCov : ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R)
    (hRest : KummerCoveredPairSeparatednessClauses K (normalizedBlowup V af) CS) :
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS :=
  isCoveredPair_of_isKummerChartSystem_of_openInModel K F X π h0 hKD ff hD hK (exists_isNormalizedBlowupModel_isOpenIn_of_isFrameOpen K F X π h0 ff hD.1.1.1)
    (exists_isNormalizedBlowupModel_isOpenIn_of_isFrameOpen K F X π h0 ff (nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD).1) hCov hRest

end Foliation.AllRanks.Global.FieldCriterion

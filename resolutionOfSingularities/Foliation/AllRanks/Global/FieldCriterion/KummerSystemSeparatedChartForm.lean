import Foliation.AllRanks.Global.FieldCriterion.KummerChartEtaleOnNormalizedCompositum

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {W : Model k K} {L : DivisorList k K} (hL : IsFrameList ff W L)
    {A1 A2 : Subalgebra k K} {h1 h2 : Fin L.length → K} (hT1 : IsTrivializedAffine W L A1 h1) (hT2 : IsTrivializedAffine W L A2 h2)
    (B : Subalgebra k E) (hB : B = frameKummerChart ff A1 L h1)
    (S : Set E) (hS : S = (frameKummerChart ff A1 L h1 : Set E) ∪ (frameKummerChart ff A2 L h2 : Set E))
    (P : Ideal (Stages.normE (Algebra.adjoin k S))) (hP : P.IsPrime) :
    Stages.IsEtaleOverAt B (Stages.normE (Algebra.adjoin k S)) (Stages.idealSet P) := by
  subst hB
  exact frameKummerChart_isEtaleOverAt_normE_adjoin_union K F X π h0 EtaleSpreading.isKummerDatum_of_trivAffine ff hL hT1 hT2 S hS P hP

theorem frameKummerChart_isEtaleOverAt_normE_adjoin_union_autImage (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {W : Model k K} {L : DivisorList k K} (hL : IsFrameList ff W L)
    {A1 A2 : Subalgebra k K} {h1 h2 : Fin L.length → K} (hT1 : IsTrivializedAffine W L A1 h1) (hT2 : IsTrivializedAffine W L A2 h2)
    (σ : E ≃ₐ[K] E) :
    ∀ P : Ideal (Stages.normE (Algebra.adjoin k ((frameKummerChart ff A1 L h1 : Set E) ∪
        Stages.autImage K σ (frameKummerChart ff A2 L h2)))), P.IsPrime →
      Stages.IsEtaleOverAt (frameKummerChart ff A1 L h1) (Stages.normE (Algebra.adjoin k ((frameKummerChart ff A1 L h1 : Set E) ∪
        Stages.autImage K σ (frameKummerChart ff A2 L h2)))) (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (frameKummerChart ff A2 L h2)) (Stages.normE (Algebra.adjoin k
        ((frameKummerChart ff A1 L h1 : Set E) ∪ Stages.autImage K σ (frameKummerChart ff A2 L h2)))) (Stages.idealSet P) := by
  intro P hP
  have e := autImage_frameKummerChart_eq ff A2 L h2 σ
  refine ⟨frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hL hT1 hT2 _ rfl _ (by rw [e]) P hP,
    frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hL hT2 hT1 _ e _ (by rw [e, Set.union_comm]) P hP⟩

theorem isKummerChartSystem_isEtaleOverAt_normE_adjoin_union_autImage (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ c c' (σ : E ≃ₐ[K] E),
    (∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.chart c) (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c'))))
        (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c'))
        (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))) (Stages.idealSet P)) ∧
    ∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.admissibleCover c) (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c'))))
        (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c'))
        (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))) (Stages.idealSet P) := by
  intro c c' σ
  obtain ⟨hYo, -, hLY⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  obtain ⟨A, h, A', m, hTA, -, hA'c, hA'sub, hAA', hm, -, hAc, hBc⟩ := hK c
  obtain ⟨B, hb, B', mb, hTB, -, hB'c, hB'sub, hBB', hmb, -, hAc', hBc'⟩ := hK c'
  rw [hAc, hBc, hAc', hBc']
  refine ⟨frameKummerChart_isEtaleOverAt_normE_adjoin_union_autImage K F X π h0 ff hLY (isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA hA'c hA'sub hAA' hm)
    (isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTB hB'c hB'sub hBB' hmb) σ,
    frameKummerChart_isEtaleOverAt_normE_adjoin_union_autImage K F X π h0 ff hD.1.1 hTA hTB σ⟩

end Foliation.AllRanks.Global.FieldCriterion

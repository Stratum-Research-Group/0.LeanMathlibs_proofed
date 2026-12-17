import Foliation.AllRanks.Global.FieldCriterion.BlowupModelsAreModels
import Foliation.AllRanks.Global.Stages.NextChartFractionsReduction

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

open Stages in

def CoveredPairSeparated (Y : Model k K) (CS : Stages.ChartSystem k E K) : Prop :=
  (∀ c c' (σ : E ≃ₐ[K] E),
    (∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.chart c) (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))) (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c')) (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))) (Stages.idealSet P)) ∧
    ∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.admissibleCover c) (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))) (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c')) (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))) (Stages.idealSet P)) ∧
  (∀ c c' (Q : Ideal (CS.chart c)) (Q' : Ideal (CS.chart c')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ Y,
    Stages.LiesOverPoint K (CS.chart c) Q R → Stages.LiesOverPoint K (CS.chart c') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ A'' B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
      CS.admissibleCover c ≤ A'' ∧ Stages.autImage K σ (CS.admissibleCover c') ≤ A'' ∧ A'' ≤ B'' ∧ CS.chart c ≤ B'' ∧ Stages.autImage K σ (CS.chart c') ≤ B'' ∧
      Stages.IsNormalDomE A'' ∧ Stages.IsNormalDomE B'' ∧
      Stages.idealSet Q'' ∩ (CS.chart c : Set E) = Stages.idealSet Q ∧ Stages.idealSet Q'' ∩ (Stages.autImage K σ (CS.chart c') : Set E) = σ '' Stages.idealSet Q' ∧
      Stages.IsEtaleOverAt (CS.chart c) B'' (Stages.idealSet Q'') ∧ Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c')) B'' (Stages.idealSet Q'') ∧
      Stages.IsEtaleOverAt (CS.admissibleCover c) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) ∧ Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c')) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)))

theorem zClause_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ c (Q : Ideal (CS.chart c)), Q.IsPrime → ∀ R ∈ normalizedBlowup V af, Stages.LiesOverPoint K (CS.chart c) Q R →
      ∃ M : Ideal (Stages.integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))), M.IsMaximal ∧
        Stages.locE (CS.chart c) Q =
          Stages.locE (Stages.integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))) M := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hYo, -, hLY⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  intro c
  obtain ⟨A, h, A', m, hTA, -, hA'c, hA'sub, hAA', hm, -, -, hBc⟩ := hK c
  rw [hBc]
  intro Q hQ R hRY hl
  have hKDB := hKD h0 ff (normalizedBlowup V af) (listOnBlowup V La Mb) A' (Fin.append h m) hLY
    (isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA hA'c hA'sub hAA' hm)
  have hB : Stages.IsNormalDomE (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) :=
    kummerChart_isNormalDomE K _ _ _ _ _ _ hKDB
  have hA'B : Statement.mapToExtension K A' ≤ frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) :=
    KummerCharts.le_kummerChart K (Statement.mapToExtension K A') _ _ _ _ (mem_of_mem_toE K A')

  have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen' K F X π ff hYo ⟨R, hRY⟩
  obtain ⟨p, hp, hlp⟩ := exists_liesOver_localizationAt_of_toE_le K hA'B hQ
  have he : Desingularization.LogRegularModels.localizationAt A' p = R :=
    eq_of_liesOver_of_liesOver K (normalizedBlowup V af) hYv _ (hA'sub ⟨p, hp, rfl⟩) R hRY _ Q hQ hlp hl
  have hA'R : A' ≤ R := he ▸ Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec ⟨p, hp, rfl⟩

  have hKL : ∀ x : K, ((x : K) : E) ∈ IntermediateField.adjoin k
      (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) : Set E) := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA'c.2.1 x
    have ha' : ((a : K) : E) ∈ IntermediateField.adjoin k (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) : Set E) :=
      IntermediateField.subset_adjoin k _ (hA'B (coe_mem_toE_of_mem ha))
    have hb' : ((b : K) : E) ∈ IntermediateField.adjoin k (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) : Set E) :=
      IntermediateField.subset_adjoin k _ (hA'B (coe_mem_toE_of_mem hb))
    have : (((a / b : K)) : E) = ((a : K) : E) / ((b : K) : E) := by push_cast; rfl
    rw [this]; exact div_mem ha' hb'
  refine Stages.exists_maximal_locE_eq_locE_integralClosure _ hB.2 Q hQ (Statement.mapToExtension K R) ?_ hl ?_
  · rintro _ ⟨x, -, rfl⟩
    exact hKL x
  · intro x hx
    refine ⟨x, ⟨?_, IntermediateField.subset_adjoin k _ hx⟩, 1, ⟨?_, ?_⟩, one_ne_zero, ?_, (div_one x).symm⟩
    · exact KummerCharts.isIntegral_mono_subalgebra (Subalgebra.map_mono hA'R) hx.1
    · exact isIntegral_one
    · exact one_mem _
    · rw [inv_one]; exact one_mem _

theorem isCoveredPair_of_isKummerChartSystem_of_cover_of_separated (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hCov : ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R)
    (hSep : CoveredPairSeparated K (normalizedBlowup V af) CS) :
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS :=
  isCoveredPair_of_isKummerChartSystem_of_smooth_of_cover K F X π h0 hKD ff hD hK hCov ⟨hSep.1, hSep.2, zClause_of_isKummerChartSystem K F X π h0 hKD ff hD hK⟩

end Foliation.AllRanks.Global.FieldCriterion

import Foliation.AllRanks.Global.FieldCriterion.InvariantBlowupInvarianceHalf
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupChain
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionEmptyExtraList

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def NormalizedBlowupCompositionTrivial : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Ys : ℕ → Model k K) (cs : ℕ → IdealSheaf k K) (l : ℕ)
    (O : Set (Subalgebra k K)), ff.IsFrameOpen (Ys 0) →
    (∀ j < l, IsCoherentIdeal (Ys j) (cs j) ∧ IsCosupportedIn (Ys j) (cs j) (pullback ff.model ff.β) ∧ Ys (j + 1) = normalizedBlowup (Ys j) (cs j) ∧
      ∀ R ∈ O, R ∈ Ys j ∧ (1 : K) ∈ cs j R) →
    ∃ i : IdealSheaf k K, IsCoherentIdeal (Ys 0) i ∧ IsCosupportedIn (Ys 0) i (pullback ff.model ff.β) ∧ (∀ R ∈ O, (1 : K) ∈ i R) ∧
      Ys l = normalizedBlowup (Ys 0) i

theorem exists_resLast_eq_nbl_nbl_of_normalizedBlowupCompositionTrivial (hNC : NormalizedBlowupCompositionTrivial K F X π) (hS : FoliationSetting K F X π) (ff : FrameData K F X π)
    (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K) (hD : ListedBlowupData K F X π ff V La af Mb)
    (CS : Stages.ChartSystem k E K) (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS)
    (S : Stages.ResolutionSequence k E K) (hSo : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∃ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i ∧ IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) ∧
      (∀ R ∈ normalizedBlowup V af, (∃ R₀ ∈ invertibleLocus V af Mb, Dominates R R₀) → (1 : K) ∈ i R) ∧
      S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i := by
  have : CharZero k := hS.2.1
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π hS ff
  have hY0t : ff.IsFrameOpen (S.coarseSpace 0) := by
    rw [hSo.1]; exact isFrameOpen_nbl ff hβ hD.1.1.1 hD.2.1 hD.2.2.1
  have hc : ∀ j < S.length, IsCoherentIdeal (S.coarseSpace j) (S.coarseIdeal j) := fun j hj => (hSo.2.2.2.2.1.2 j hj).2.1
  have hst : ∀ j < S.length, S.coarseSpace (j + 1) = normalizedBlowup (S.coarseSpace j) (S.coarseIdeal j) := fun j hj => (hSo.2.2.2.2.1.2 j hj).2.2.1
  have hopen : ∀ j ≤ S.length, ff.IsFrameOpen (S.coarseSpace j) := by
    intro j
    induction j with
    | zero => intro _; exact hY0t
    | succ j ih =>
      intro hj
      have hj' : j < S.length := hj
      rw [hst j hj']
      exact isFrameOpen_nbl ff hβ (ih hj'.le) (hc j hj')
        (resIdeal_isCosupportedIn_overB K F X π hS ff hβ hD hCP hSo hNE j hj' (ih hj'.le))
  have hcc : ∀ j < S.length, IsCosupportedIn (S.coarseSpace j) (S.coarseIdeal j) (pullback ff.model ff.β) := fun j hj =>
    resIdeal_isCosupportedIn_overB K F X π hS ff hβ hD hCP hSo hNE j hj (hopen j hj.le)
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := hNC hS ff S.coarseSpace S.coarseIdeal S.length (invertibleLocus V af Mb) hY0t fun j hj =>
    ⟨hc j hj, hcc j hj, hst j hj, fun R hR =>
      ⟨(mem_resolutionSequence_of_mem_invertibleLocus K F X π hS ff hD.2.1 hCP hSo hNE R hR j hj.le).1,
        (mem_resolutionSequence_of_mem_invertibleLocus K F X π hS ff hD.2.1 hCP hSo hNE R hR j hj.le).2 hj⟩⟩
  rw [hSo.1] at hi1 hi2 hi4
  refine ⟨i, hi1, hi2, ?_, hi4⟩
  rintro R hR ⟨R₀, hR₀, hd⟩
  have hRR : R = R₀ := eq_of_dominates_mem_invertibleLocus K F X π hS ff hD.2.1 hCP hSo hNE R₀ hR₀ 0 (Nat.zero_le _) R
    (by rw [hSo.1]; exact hR) hd
  rw [hRR]
  exact hi3 R₀ hR₀

theorem invariantBlowup_of_derivationsPreserveReesValuations (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hRS : DerivationsPreserveReesValuations K F X π)
    (hNC : NormalizedBlowupCompositionTrivial K F X π) (hS : FoliationSetting K F X π) (ff : FrameData K F X π)
    (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K) (hD : ListedBlowupData K F X π ff V La af Mb)
    (CS : Stages.ChartSystem k E K) (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS)
    (S : Stages.ResolutionSequence k E K) (hSo : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionIdealInvariant K F X π ff V La af Mb S :=
  ⟨exists_resLast_eq_nbl_nbl_of_normalizedBlowupCompositionTrivial K F X π hNC hS ff V La af Mb hD CS hCP S hSo hNE,
    isInvariant_of_derivationsPreserveReesValuations K F X π hb hEt hRS hS ff V La af Mb hD CS hK hCP S hSo⟩

theorem resolutionForListsInvariance_of_derivationsPreserveReesValuations (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hRS : DerivationsPreserveReesValuations K F X π)
    (hNC : NormalizedBlowupCompositionTrivial K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo
  exact invariantBlowup_of_derivationsPreserveReesValuations K F X π hb hEt hRS hNC hS ff V La af Mb hD CS hK hCP S hSo
    (hNEall hS ff V La af Mb hD CS hK hCP)

end Foliation.AllRanks.Global.FieldCriterion

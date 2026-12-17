import Foliation.AllRanks.Global.ListedStructures.ResolutionForListsStage
import Foliation.AllRanks.Global.ListedStructures.CutOpenSubset

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Gen
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem resolvedList_apply_left (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (a : Fin La.length) :
    (FieldCriterion.resolvedList V La Mb af S).divisor (Fin.castAdd S.length (Fin.castAdd Mb.length a)) = pullback (normalizedBlowup V af) (pullback V (La.divisor a)) ∧
    (FieldCriterion.resolvedList V La Mb af S).order (Fin.castAdd S.length (Fin.castAdd Mb.length a)) = La.order a := by
  constructor
  · have h1 : (FieldCriterion.resolvedList V La Mb af S).divisor (Fin.castAdd S.length (Fin.castAdd Mb.length a)) =
        pullback (normalizedBlowup V af) ((FieldCriterion.listOnBlowup V La Mb).divisor (Fin.castAdd Mb.length a)) := Fin.append_left _ _ _
    have h2 : (FieldCriterion.listOnBlowup V La Mb).divisor (Fin.castAdd Mb.length a) = pullback V (La.divisor a) := Fin.append_left _ _ _
    rw [h1, h2]
  · have h1 : (FieldCriterion.resolvedList V La Mb af S).order (Fin.castAdd S.length (Fin.castAdd Mb.length a)) =
        (FieldCriterion.listOnBlowup V La Mb).order (Fin.castAdd Mb.length a) := Fin.append_left _ _ _
    have h2 : (FieldCriterion.listOnBlowup V La Mb).order (Fin.castAdd Mb.length a) = La.order a := Fin.append_left _ _ _
    rw [h1, h2]

theorem resolvedList_apply_mid (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (c : Fin Mb.length) :
    (FieldCriterion.resolvedList V La Mb af S).divisor (Fin.castAdd S.length (Fin.natAdd La.length c)) = pullback (normalizedBlowup V af) (Mb.divisor c) := by
  have h1 : (FieldCriterion.resolvedList V La Mb af S).divisor (Fin.castAdd S.length (Fin.natAdd La.length c)) =
      pullback (normalizedBlowup V af) ((FieldCriterion.listOnBlowup V La Mb).divisor (Fin.natAdd La.length c)) := Fin.append_left _ _ _
  have h2 : (FieldCriterion.listOnBlowup V La Mb).divisor (Fin.natAdd La.length c) = Mb.divisor c := Fin.append_right _ _ _
  rw [h1, h2]

theorem resolvedList_apply_right (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (j : Fin S.length) :
    (FieldCriterion.resolvedList V La Mb af S).divisor (Fin.natAdd (La.length + Mb.length) j) = pullback (S.coarseSpace j.val) (S.coarseIdeal j.val) :=
  Fin.append_right _ _ _

theorem resolvedList_apply_of_lt (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (b : Fin (La.length + Mb.length + S.length)) (h : b.val < La.length) :
    (FieldCriterion.resolvedList V La Mb af S).divisor b = pullback (normalizedBlowup V af) (pullback V (La.divisor ⟨b.val, h⟩)) ∧
    (FieldCriterion.resolvedList V La Mb af S).order b = La.order ⟨b.val, h⟩ := by
  obtain ⟨bv, hbv⟩ := b
  exact resolvedList_apply_left V La Mb af S ⟨bv, h⟩

theorem resolvedList_apply_of_mem_middle (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (b : Fin (La.length + Mb.length + S.length)) (h1 : La.length ≤ b.val) (h2 : b.val < La.length + Mb.length) :
    (FieldCriterion.resolvedList V La Mb af S).divisor b = pullback (normalizedBlowup V af) (Mb.divisor ⟨b.val - La.length, by omega⟩) := by
  obtain ⟨bv, hbv⟩ := b
  have e := resolvedList_apply_mid V La Mb af S ⟨bv - La.length, by simp at h2 h1; omega⟩
  have hbb : (Fin.castAdd S.length (Fin.natAdd La.length (⟨bv - La.length, by simp at h2 h1; omega⟩ : Fin Mb.length)) :
      Fin (La.length + Mb.length + S.length)) = ⟨bv, hbv⟩ := Fin.ext (by simp at h1 ⊢; omega)
  exact (congrArg (FieldCriterion.resolvedList V La Mb af S).divisor hbb).symm.trans e

theorem resolvedList_apply_of_le (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (b : Fin (La.length + Mb.length + S.length)) (h : La.length + Mb.length ≤ b.val) :
    (FieldCriterion.resolvedList V La Mb af S).divisor b = pullback (S.coarseSpace (b.val - (La.length + Mb.length))) (S.coarseIdeal (b.val - (La.length + Mb.length))) := by
  obtain ⟨bv, hbv⟩ := b
  have hj : bv - (La.length + Mb.length) < S.length := by simp at h; omega
  have e := resolvedList_apply_right V La Mb af S ⟨_, hj⟩
  have hbb : (Fin.natAdd (La.length + Mb.length) (⟨_, hj⟩ : Fin S.length) : Fin (La.length + Mb.length + S.length)) = ⟨bv, hbv⟩ :=
    Fin.ext (by simp at h ⊢; omega)
  exact (congrArg (FieldCriterion.resolvedList V La Mb af S).divisor hbb).symm.trans e

theorem resolutionSequence_dominates_chain (S : Stages.ResolutionSequence k E K) (h : ∀ i < S.length, S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i)) :
    ∀ m j, j + m ≤ S.length → ∀ R ∈ S.coarseSpace (j + m), ∃ R' ∈ S.coarseSpace j, Dominates R R' := by
  intro m
  induction m with
  | zero => intro j _ R hR; exact ⟨R, hR, dominates_refl R⟩
  | succ m ih =>
    intro j hj R hR
    rw [show j + (m + 1) = (j + m) + 1 from rfl, h (j + m) (by omega)] at hR
    obtain ⟨R1, hR1, hd⟩ := exists_dominates_of_mem_nbl hR
    obtain ⟨R2, hR2, hd2⟩ := ih j (by omega) R1 hR1
    exact ⟨R2, hR2, dominates_trans hd hd2⟩

end Gen

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listResolutionListed_trailing (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hD1 : UpperRegionListed K F X π)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (G : ListResolutionChoice (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) ff) :
    (∀ b : Fin G.resolvedList.length, ∀ h : b.val < G.blowupChoice.second.first.list₁.length,
      G.resolvedList.order b = G.blowupChoice.second.first.list₁.order ⟨b.val, h⟩ ∧
      ∀ R ∈ G.resolvedPiece, G.resolvedList.divisor b R = pullback G.blowupChoice.second.first.upperRegion (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R) ∧
    ∀ b : Fin G.resolvedList.length, G.blowupChoice.second.first.list₁.length ≤ b.val → ∀ R ∈ G.blowupChoice.second.first.trivialLocus, IsDivisorZeroAt (G.resolvedList.divisor b) R := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hom := mem_invertibleLocus_of_mem_trivialLocus K F X π hL4 hS ff G.blowupChoice
  obtain ⟨hLP, hI, hC, hML, hME, -, -, hMz⟩ := hL4 hS ff G.blowupChoice
  have hData : FieldCriterion.ListedBlowupData K F X π ff G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauIdeal G.blowupChoice.tauDivisorList := ⟨hLP, hI, hC, hML, hME⟩
  obtain ⟨CS, Sq, hK, hCP, hSq, hY, hL⟩ := G.isListResolution
  obtain ⟨-, hrest⟩ := hL3 hS ff _ _ _ _ hData
  obtain ⟨hii, hiii, -, -⟩ := hrest CS hK hCP Sq hSq
  obtain ⟨-, hW₁, -, hV₁W, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G.blowupChoice.second.first
  have hY₁V₁ : IsOpenSubspace G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.V₁ := (hD1 hS ff G.blowupChoice.second.first).1
  have hY₁sub : G.blowupChoice.second.first.upperRegion ⊆ normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁ := fun R hR => hV₁W.1 (hY₁V₁.1 hR)
  have hY₁o : IsOpenSubspace G.blowupChoice.second.first.upperRegion (normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁) := ⟨hY₁sub, hY₁V₁.2⟩
  have hstep : ∀ i < Sq.length, Sq.coarseSpace (i + 1) = normalizedBlowup (Sq.coarseSpace i) (Sq.coarseIdeal i) := fun i hi => (hSq.2.2.2.2.1.2 i hi).2.2.1
  have h0 : Sq.coarseSpace 0 = normalizedBlowup G.blowupChoice.second.first.upperRegion G.blowupChoice.tauIdeal := hSq.1
  have hRY : ∀ R ∈ G.blowupChoice.second.first.trivialLocus, R ∈ G.blowupChoice.second.first.upperRegion := by
    intro R hR
    rcases hR with h | h
    · exact h.1
    · exact h.1

  have hall : ∀ R ∈ G.blowupChoice.second.first.trivialLocus, ∀ j ≤ Sq.length, R ∈ Sq.coarseSpace j := by
    intro R hR j hj
    have hRl : R ∈ Sq.coarseSpace Sq.length := (hii.2.2.2.1 R (hom R hR)).1
    obtain ⟨R', hR', hd⟩ := resolutionSequence_dominates_chain Sq hstep (Sq.length - j) j (by omega) R
      (by rw [show j + (Sq.length - j) = Sq.length by omega]; exact hRl)
    obtain ⟨R0, hR0, hd0⟩ := resolutionSequence_dominates_chain Sq hstep j 0 (by omega) R' (by rw [Nat.zero_add]; exact hR')
    rw [h0] at hR0
    obtain ⟨R1, hR1, hd1⟩ := exists_dominates_of_mem_nbl hR0
    have hlocR : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW₁ (hY₁sub (hRY R hR))
    have hd01 : Dominates R' R1 := dominates_trans hd0 hd1
    have hRR1 : R = R1 := LogOrder.eq_of_dominates_of_mem_variety (subalgebraSpectrumProperties k) hW₁ hlocR (hY₁sub (hRY R hR))
      (hY₁sub hR1) (dominates_refl R) (dominates_trans hd hd01)
    have hle : R ≤ R' := by rw [hRR1]; exact hd01.1
    have hR'R : R' = R := le_antisymm hd.1 hle
    rw [← hR'R]; exact hR'
  have key : ∀ L : DivisorList k K, L = FieldCriterion.resolvedList G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauDivisorList G.blowupChoice.tauIdeal Sq →
      (∀ b : Fin L.length, ∀ h : b.val < G.blowupChoice.second.first.list₁.length,
        L.order b = G.blowupChoice.second.first.list₁.order ⟨b.val, h⟩ ∧
        ∀ R ∈ G.resolvedPiece, L.divisor b R = pullback G.blowupChoice.second.first.upperRegion (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R) ∧
      ∀ b : Fin L.length, G.blowupChoice.second.first.list₁.length ≤ b.val → ∀ R ∈ G.blowupChoice.second.first.trivialLocus, IsDivisorZeroAt (L.divisor b) R := by
    intro L hLeq
    subst hLeq
    refine ⟨?_, ?_⟩
    · intro b hb
      have e := resolvedList_apply_of_lt G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauDivisorList G.blowupChoice.tauIdeal Sq b hb
      refine ⟨e.2, fun R hR => ?_⟩
      rw [e.1]
      have hRs : R ∈ normalizedBlowup G.blowupChoice.tauBlowup G.blowupIdeal := G.blowupIdeal_spec.2.2.2 ▸ hR
      obtain ⟨R0, hR0, hd0⟩ := exists_dominates_of_mem_nbl hRs
      obtain ⟨R1, hR1, -⟩ := exists_dominates_of_mem_nbl (V := G.blowupChoice.second.first.upperRegion) (c := G.blowupChoice.tauIdeal) hR0
      have hY1v : IsNormalVariety G.blowupChoice.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ hY₁o ⟨R1, hR1⟩
      have hYτ := (ChartProperties.normalizedBlowupChartDescription k).var hY1v hI
      have hSigv := (ChartProperties.normalizedBlowupChartDescription k).var (W := G.blowupChoice.tauBlowup) hYτ.1 G.blowupIdeal_spec.1
      exact (ChartProperties.idealSheafAxioms k).pull_pull hY1v hYτ.1 (fun R' hR' => exists_dominates_of_mem_nbl hR') (Seeing.isLocalSubalgebra_of_mem_isVariety hSigv.1 hRs)
        ⟨R0, hR0, hd0⟩
    · intro b hb R hR
      have hRall := hall R hR
      have hlocR : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW₁ (hY₁sub (hRY R hR))
      have hlt : b.val < G.blowupChoice.second.first.list₁.length + G.blowupChoice.tauDivisorList.length + Sq.length := b.isLt
      by_cases hm : b.val < G.blowupChoice.second.first.list₁.length + G.blowupChoice.tauDivisorList.length
      · rw [resolvedList_apply_of_mem_middle G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauDivisorList G.blowupChoice.tauIdeal Sq b hb hm]
        have hR0 : R ∈ Sq.coarseSpace 0 := hRall 0 (Nat.zero_le _)
        rw [h0] at hR0
        have hY1v : IsNormalVariety G.blowupChoice.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ hY₁o ⟨R, hRY R hR⟩
        have hYτ := (ChartProperties.normalizedBlowupChartDescription k).var hY1v hI
        have hz : IsDivisorZeroAt (G.blowupChoice.tauDivisorList.divisor ⟨b.val - G.blowupChoice.second.first.list₁.length, by omega⟩) R :=
          hMz _ R ⟨hR0, R, hR, dominates_refl R⟩
        unfold IsDivisorZeroAt at hz ⊢
        rw [(ChartProperties.idealSheafAxioms k).pull_at hYτ.1 hR0 hlocR (dominates_refl R), hz]
        unfold spanIn
        rw [Submodule.span_span]
      · have hj : b.val - (G.blowupChoice.second.first.list₁.length + G.blowupChoice.tauDivisorList.length) < Sq.length := by omega
        rw [resolvedList_apply_of_le G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauDivisorList G.blowupChoice.tauIdeal Sq b (by omega)]
        exact (hiii.1 _ hj).2.2.2 R (hRall _ (by omega)) ⟨R, hom R hR, dominates_refl R⟩
  exact key G.resolvedList hL

theorem listResolutionListedForKummer_of (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hD1 : UpperRegionListed K F X π) :
    ListResolutionListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) := by
  intro hS ff G
  obtain ⟨a1, a2, a3, a4⟩ := listResolutionChoice_isListedPiece_isEffective_preimageModel_eq K F X π hL3 hL4 hD1 hS ff G
  obtain ⟨a5, a6⟩ := listResolutionListed_trailing K F X π hL3 hL4 hD1 hS ff G
  exact ⟨a1, a2, a3, a4, a5, a6⟩

end Main

end Foliation.AllRanks.Global.ListedStructures

import Foliation.AllRanks.Global.FieldCriterion.CommonEtaleNeighbourhood
import Foliation.AllRanks.Global.FieldCriterion.KummerChartGoodnessBridge
import Foliation.AllRanks.Global.Stages.AdmissibilitySplitAtZ
import Foliation.AllRanks.Global.Stages.AdmissibleOffZCore
import Foliation.AllRanks.Global.LocalGoodness.ListNonVacuity

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def LocalizedAdmissibleCover : Prop :=
  FoliationSetting K F X π → ∀ (Y : Model k K), (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (Bx : Subalgebra k E) (Sx : Subgroup (E ≃ₐ[K] E)) (A₀ : Subalgebra k K) (g : E),
    (∀ a : K, (a : E) ∈ Stages.fracE Bx) →
    (∀ P : Ideal (Stages.fixedSubalgebra K Bx Sx), P.IsPrime →
      Stages.EtaleOverCoarseAt K Y (Stages.fixedSubalgebra K Bx Sx) (Stages.idealSet P)) →
    Stages.IsAdmissibleCoverE K X π (Stages.fixedSubalgebra K Bx Sx) Bx →
    IsAffineChart A₀ → spec A₀ ⊆ Y → g ∈ Stages.fixedSubalgebra K Bx Sx → g ≠ 0 →
    Statement.mapToExtension K A₀ ≤ Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g →
    Stages.IsEtaleOver (Statement.mapToExtension K A₀) (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) →
    InvariantIdeals.IsAdmissibleCover (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) (InvariantIdeals.awayIn Bx g)
      (InvariantIdeals.sectionsOnPiece K (pullback X π) A₀)

def LocalizedGoodCoverBridgeOnOpenOfType : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Y : Model k K), ff.IsFrameOpen Y →
  (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (Bx : Subalgebra k E) (Sx : Subgroup (E ≃ₐ[K] E)) (A₀ : Subalgebra k K) (g : E),
    (∀ a : K, (a : E) ∈ Stages.fracE Bx) →
    (∀ P : Ideal (Stages.fixedSubalgebra K Bx Sx), P.IsPrime →
      Stages.EtaleOverCoarseAt K Y (Stages.fixedSubalgebra K Bx Sx) (Stages.idealSet P)) →
    Stages.IsAdmissibleCoverE K X π (Stages.fixedSubalgebra K Bx Sx) Bx → goodAdmissibleCoverFn K F X π Bx →
    IsAffineChart A₀ → spec A₀ ⊆ Y → g ∈ Stages.fixedSubalgebra K Bx Sx → g ≠ 0 →
    Statement.mapToExtension K A₀ ≤ Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g →
    Stages.IsEtaleOver (Statement.mapToExtension K A₀) (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) →
    IsIntegrallyClosed (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) ∧
    ∃ A' : Subalgebra k E,
      InvariantIdeals.IsGoodAdmissibleCover K F (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) A' (InvariantIdeals.sectionsOnPiece K (pullback X π) A₀) ∧
      InvariantIdeals.fractionFieldIn A' ≤ InvariantIdeals.fractionFieldIn (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) ⊔ InvariantIdeals.fractionFieldIn Bx

theorem liesOver_point_of_etaleOverCoarseAt [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) {Y : Model k K}
    (hY : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) {A₁ Bx : Subalgebra k E} (hA₁B : A₁ ≤ Bx)
    (hEOC : ∀ P : Ideal A₁, P.IsPrime → Stages.EtaleOverCoarseAt K Y A₁ (Stages.idealSet P)) :
    ∀ Q : Ideal Bx, Q.IsPrime → ∃ R ∈ X, Stages.LiesOverPoint K Bx Q R := by
  intro Q hQ
  obtain ⟨W, hW, hYW⟩ := hY
  have hP : (Q.comap (Subalgebra.inclusion hA₁B)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨A₀, -, hA₀Y, g, hgA, hgP, hle, -⟩ := hEOC _ hP
  have hgQ : (⟨g, hA₁B hgA⟩ : Bx) ∉ Q := fun hm => hgP ⟨⟨g, hgA⟩, hm, rfl⟩
  have hLl : IsLocalSubalgebra (localizationAt Bx Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hBL : Bx ≤ localizationAt Bx Q := LogCharts.UnitParts.le_localization Bx Q
  have hgU : IsUnitIn (localizationAt Bx Q) g := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hA₁B hgA⟩).2 hgQ
  have hAL : Stages.awayE A₁ g ≤ localizationAt Bx Q :=
    Algebra.adjoin_le (Set.union_subset (fun y hy => hBL (hA₁B hy)) (Set.singleton_subset_iff.2 hgU.2.2))
  have hTl : IsLocalSubalgebra (restrictK K (localizationAt Bx Q)) := isFrameLocalization_restrictK K hLl
  have hA₀T : A₀ ≤ restrictK K (localizationAt Bx Q) := fun b hb => hAL (hle ⟨b, hb, rfl⟩)
  obtain ⟨y, ⟨hyA, hdy⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hTl hA₀T
  have hyY : y ∈ Y := hA₀Y hyA
  obtain ⟨J, -, -, hWeq, -⟩ := hW
  have hyW : y ∈ normalizedBlowup X J := by rw [← hWeq]; exact hYW.1 hyY
  obtain ⟨R, hRX, hdR⟩ := exists_dominated_of_mem_nbl hyW
  refine ⟨R, hRX, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := he
    exact hdy.1 (hdR.1 ha)
  · obtain ⟨⟨a, ha, rfl⟩, hnU⟩ := he
    have haN : a ∈ nonUnits R := ⟨ha, fun hU => hnU ((isUnitIn_toE_iff K a).2 hU)⟩
    have haT := hdy.2 (hdR.2 haN)
    exact ⟨haT.1, fun hU => haT.2 ((isUnitIn_restrictK_iff K a).2 hU)⟩

theorem localizedGoodCoverBridgeOnOpenOfType_of_localizedAdmissibleCover (hAdm : LocalizedAdmissibleCover K F X π) : LocalizedGoodCoverBridgeOnOpenOfType K F X π := by
  intro h0 ff Y hYo hY Bx Sx A₀ g hKB hEOC hAdmE hG hA₀ hA₀Y hgA hg0 hle hEtS
  haveI : IsAlgClosed k := h0.1
  haveI : CharZero k := h0.2.1
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hKE : Algebra.IsAlgebraic K E := h0.2.2.2.1
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := h0.2.2.2.2.2.2.1
  have hadm := hAdm h0 Y hY Bx Sx A₀ g hKB hEOC hAdmE hA₀ hA₀Y hgA hg0 hle hEtS
  have hA₁B : Stages.fixedSubalgebra K Bx Sx ≤ Bx := hAdmE.1
  have hgB : g ∈ Bx := hA₁B hgA
  have hBfg : Bx.FG := hAdmE.2.1.1
  have hKBx : K ≤ InvariantIdeals.fractionFieldIn Bx := Stages.le_fracE_of_forall_mem_fracE K hKB
  have hCX := liesOver_point_of_etaleOverCoarseAt K X π hX hY hA₁B hEOC
  have hGg := Stages.goodPP1_awayE K hKE F X π hX hπ Bx hBfg hKBx hCX hgB hg0 hG
  have hAC : Statement.mapToExtension K A₀ ≤ InvariantIdeals.awayIn Bx g :=
    hle.trans (awayIn_mono_left hA₁B g)
  have hspan := spanIn_piGens_eq_spanIn_idealOnChart K F X π h0 ff (isFrameList_empty ff hYo)
    (A := A₀) (h := Fin.elim0) ⟨hA₀, hA₀Y, fun a => a.elim0⟩ (InvariantIdeals.awayIn Bx g) hAC
  refine ⟨hadm.1, InvariantIdeals.awayIn Bx g, ⟨hadm, isGood_congr_spanIn K F hspan.symm hGg⟩, ?_⟩
  rw [InvariantIdeals.fractionFieldIn_awayIn hgB]
  exact le_sup_right

theorem resolutionCoverAt_of_localizedGoodCoverBridgeOnOpenOfType (h0 : FoliationSetting K F X π) (hBr : LocalizedGoodCoverBridgeOnOpenOfType K F X π) (ff : FrameData K F X π)
    (hX : IsNormalVariety X) {S : Stages.ResolutionSequence k E K} (hYo : ff.IsFrameOpen (S.coarseSpace S.length))
    (h1 : Stages.LastStageGoodPointCharts K goodAdmissibleCoverFn F X π S) (h1p : Stages.StagesAreNormalizedBlowups K X π S) :
    ResolutionCoverAt K F X π S := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  intro x hx
  obtain ⟨Bx, Sx, hEt, -, ⟨Q, ⟨hQ, hQx⟩, -⟩, hEOC, hAdm, hG⟩ := h1 x hx
  obtain ⟨W, hW, hYW⟩ := (h1p.1 S.length le_rfl).1
  have hv : IsNormalVariety (S.coarseSpace S.length) := isNormalVariety_of_openIn_model hX hW hYW ⟨x, hx⟩
  have hA₁B : Stages.fixedSubalgebra K Bx Sx ≤ Bx := hAdm.1
  have hP₁ : (Q.comap (Subalgebra.inclusion hA₁B)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨A₀, hA₀, hA₀Y, g, hgA, hgP, hle, hEtS⟩ := hEOC _ hP₁
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hgP ⟨0, Ideal.zero_mem _, rfl⟩
  have hgQ : (⟨g, hA₁B hgA⟩ : Bx) ∉ Q := fun hm => hgP ⟨⟨g, hgA⟩, hm, rfl⟩
  obtain ⟨hnorm, A', hA', hfr⟩ :=
    hBr h0 ff (S.coarseSpace S.length) hYo ⟨W, hW, hYW⟩ Bx Sx A₀ g hEt.2.1 hEOC hAdm hG hA₀ hA₀Y hgA hg0 hle hEtS
  have hLl : IsLocalSubalgebra (localizationAt Bx Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hBL : Bx ≤ localizationAt Bx Q := LogCharts.UnitParts.le_localization Bx Q
  have hgU : IsUnitIn (localizationAt Bx Q) g := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hA₁B hgA⟩).2 hgQ
  have hAL : Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g ≤ localizationAt Bx Q :=
    Algebra.adjoin_le (Set.union_subset (fun y hy => hBL (hA₁B hy))
      (Set.singleton_subset_iff.2 hgU.2.2))
  obtain ⟨hh, het⟩ := hEtS
  have hTl : IsLocalSubalgebra (restrictK K (localizationAt Bx Q)) := isFrameLocalization_restrictK K hLl
  have hA₀T : A₀ ≤ restrictK K (localizationAt Bx Q) := fun b hb => hAL (hle ⟨b, hb, rfl⟩)
  obtain ⟨y, ⟨hyA, hdy⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hTl hA₀T
  have hxT : x ≤ restrictK K (localizationAt Bx Q) := fun a ha => hQx.1 ⟨a, ha, rfl⟩
  have hdx : Dominates (restrictK K (localizationAt Bx Q)) x := by
    refine ⟨hxT, fun a ha => ⟨hxT ha.1, fun hU => ?_⟩⟩
    have hnE : (a : E) ∈ nonUnits (Statement.mapToExtension K x) :=
      ⟨⟨a, ha.1, rfl⟩, fun hU' => ha.2 ((isUnitIn_toE_iff K a).1 hU')⟩
    exact (hQx.2 hnE).2 ((isUnitIn_restrictK_iff K a).1 hU)
  have hyx : y = x := (ChartProperties.normalVarietyProperties k).dom_eq hv (hA₀Y hyA) hx hTl hdy hdx
  rw [hyx] at hyA
  have hA₀x : A₀ ≤ x := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hyA).2.1
  let N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace S.length) :=
    { piece := A₀, etaleRing := Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g, isChart_piece := hA₀, spec_piece_subset := hA₀Y, piece_le_etaleRing := hle,
      etale := het, isIntegrallyClosed := hnorm }
  refine ⟨Bx, hEt, Q, hQ, hQx, N, ⟨hyA, Localizations.comapMaximalIdeal hAL hLl, Localizations.isPrime_comapMaximalIdeal hAL hLl, fun b hb => ?_⟩,
    hAL, A', hA', hfr⟩
  rw [Localizations.mem_comapMaximalIdeal_iff hAL hLl]
  show ¬ IsUnitIn (localizationAt Bx Q) (b : E) ↔ b ∈ nonUnits x
  constructor
  · intro hn
    refine ⟨hA₀x hb, fun hU => hn ?_⟩
    exact ⟨hQx.1 ⟨b, hU.1, rfl⟩, ((isUnitIn_toE_iff K b).2 hU).2.1, hQx.1 ((isUnitIn_toE_iff K b).2 hU).2.2⟩
  · intro hb' hU
    exact (hdx.2 hb').2 ((isUnitIn_restrictK_iff K b).2 hU)

theorem lastStepBlowupAndListed_of_localizedAdmissibleCover (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hL1i : ChartFieldKummerForm K F X π) (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u})
    (hAdm : LocalizedAdmissibleCover K F X π) (ff : FrameData K F X π) {V : Model k K}
    {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S ∧ ResolvedListIsListedPiece K F X π ff V La af Mb S := by
  have hNE := nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 hKD ff hD hK
  have hYo : ff.IsFrameOpen (S.coarseSpace S.length) := (resLast_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE).1
  have hRC : ResolutionCoverAt K F X π S :=
    resolutionCoverAt_of_localizedGoodCoverBridgeOnOpenOfType K F X π h0 (localizedGoodCoverBridgeOnOpenOfType_of_localizedAdmissibleCover K F X π hAdm) ff hCP.2.1 hYo hS.2.2.2.1 hS.2.2.2.2.1
  refine ⟨lastStepNormalizedBlowup_of_resolutionCoverAt K F X π h0 ff hD hCP hS hNE hRC, ?_⟩
  exact lastStepListedPiece_of_fieldCriterionHypothesesAt_of_isKummerChartSystem K F X π h0 hKD hL2 hL0a ff hD hK hCP hS
    (fieldCriterionHypothesesAt_of_commonEtaleRefinement K F X π h0 hL1i hL6d (commonEtaleRefinement K F X π) ff hD hK hCP hS hNE hRC)

end Foliation.AllRanks.Global.FieldCriterion

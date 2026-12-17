import Foliation.AllRanks.Global.FieldCriterion.ResolutionLastStepKummer
import Foliation.AllRanks.Global.FieldCriterion.KummerSystemCoveredPair
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def CommonEtaleRefinement : Prop :=
  FoliationSetting K F X π → ∀ (Y : Model k K), (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (N N₁ : InvariantIdeals.EtaleNeighborhood K Y) (x : Subalgebra k K) (O : Subalgebra k E), IsLocalSubalgebra O → N.etaleRing ≤ O → N₁.etaleRing ≤ O →
    Dominates O (Statement.mapToExtension K x) → N.LiesOver x → N₁.LiesOver x →
    ∃ N₂ : InvariantIdeals.EtaleNeighborhood K Y, N₂.piece = N.piece ∧ N₂.LiesOver x ∧ N.etaleRing ≤ N₂.etaleRing ∧ N₁.etaleRing ≤ N₂.etaleRing ∧ InvariantIdeals.IsEtaleOver N.etaleRing N₂.etaleRing

section Gen

variable {L : Type u} [Field L] [Algebra k L]

theorem dominates_locAt_of_idealSet_inter {B B'' : Subalgebra k L} {Q : Ideal B} {Q'' : Ideal B''} (hQ : Q.IsPrime) (hQ'' : Q''.IsPrime)
    (hle : B ≤ B'') (htr : Stages.idealSet Q'' ∩ (B : Set L) = Stages.idealSet Q) :
    Dominates (localizationAt B'' Q'') (localizationAt B Q) := by
  have hnot : ∀ b : B, b ∉ Q → (⟨b, hle b.2⟩ : B'') ∉ Q'' := by
    intro b hb hb''
    have : (b : L) ∈ Stages.idealSet Q'' ∩ (B : Set L) := ⟨⟨_, hb'', rfl⟩, b.2⟩
    rw [htr] at this
    obtain ⟨b', hb', hbe⟩ := this
    exact hb (by rwa [show b = b' from Subtype.ext hbe.symm])
  have hin : ∀ b : B, b ∈ Q → (⟨b, hle b.2⟩ : B'') ∈ Q'' := by
    intro b hb
    have : (b : L) ∈ Stages.idealSet Q := ⟨b, hb, rfl⟩
    rw [← htr] at this
    obtain ⟨⟨c, hc⟩, hcQ, hce⟩ := this.1
    have : (⟨c, hc⟩ : B'') = ⟨b, hle b.2⟩ := Subtype.ext hce
    rw [← this]; exact hcQ
  have hsub : localizationAt B Q ≤ localizationAt B'' Q'' := by
    apply Algebra.adjoin_le
    apply Set.union_subset
    · intro y hy; exact LogCharts.UnitParts.le_localization B'' Q'' (hle hy)
    · rintro y ⟨b, hb, rfl⟩
      exact ((AwaySubalgebras.isUnitIn_localizationAt_iff hQ'' ⟨b, hle b.2⟩).2 (hnot b hb)).2.2
  refine ⟨hsub, fun y hy => ⟨hsub hy.1, fun hU => hy.2 ?_⟩⟩
  obtain ⟨-, hloc⟩ := Localizations.isLocalizationOf_localizationAt hQ
  obtain ⟨a, ha, s, hs, hsU, rfl⟩ := hloc y hy.1
  have haQ : (⟨a, ha⟩ : B) ∉ Q := by
    intro haQ
    have h1 := hin ⟨a, ha⟩ haQ
    apply AwaySubalgebras.not_isUnitIn_localizationAt_of_mem hQ'' h1
    have hsU'' : IsUnitIn (localizationAt B'' Q'') s := ⟨hsub hsU.1, hsU.2.1, hsub hsU.2.2⟩
    have : a = (a / s) * s := by field_simp [hsU.2.1]
    show IsUnitIn (localizationAt B'' Q'') a
    rw [this]; exact isUnitIn_mul_of_isUnitIn hU hsU''
  have haU : IsUnitIn (localizationAt B Q) a := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨a, ha⟩).2 haQ
  exact ⟨hy.1, div_ne_zero haU.2.1 hsU.2.1, by
    rw [inv_div, div_eq_mul_inv]; exact (localizationAt B Q).mul_mem hsU.1 haU.2.2⟩

end Gen

theorem isKummerChartsOf_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    (hK : IsKummerChartSystem K F X π ff V La af Mb CS) : IsKummerChartsOf K F X π ff (normalizedBlowup V af) (listOnBlowup V La Mb) CS := by
  intro c
  obtain ⟨A, h, A', m, hTA, -, hA'c, hA'sub, hAA', hm, -, -, hBc⟩ := hK c
  exact ⟨A', Fin.append h m, isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA hA'c hA'sub hAA' hm, hBc⟩

theorem fieldCriterionHypothesesAt_of_commonEtaleRefinement (h0 : FoliationSetting K F X π) (hL1i : ChartFieldKummerForm K F X π) (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u})
    (hRef : CommonEtaleRefinement K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hRC : ResolutionCoverAt K F X π S) :
    FieldCriterionHypothesesAt K F X π ff (S.coarseSpace S.length) (resolvedList V La Mb af S) := by
  haveI : IsAlgClosed k := h0.1
  haveI : CharZero k := h0.2.1
  haveI : IsAlgClosed E := h0.2.2.1
  have hKE : Algebra.IsAlgebraic K E := h0.2.2.2.1
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hYo : ff.IsFrameOpen (S.coarseSpace S.length) := (resLast_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE).1
  have hLY : IsFrameList ff (normalizedBlowup V af) (listOnBlowup V La Mb) := (nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD).2.2
  intro x hx hh hhh
  obtain ⟨B, hEtB, Q, hQ, hQx, N, hN, hNA, A', hA', hfr⟩ := hRC x hx.1
  obtain ⟨N₁, hN₁, B'', Q'', hQ'', hBB, hN₁B, htr, -, -, hfrB⟩ :=
    hL1i h0 ff V (normalizedBlowup V af) (listOnBlowup V La Mb) CS hLY hCP (isKummerChartsOf_of_isKummerChartSystem K F X π h0 ff hD hK) S hS x hx B hEtB Q hQ
      hQx hh hhh
  have hO : IsLocalSubalgebra (localizationAt B'' Q'') := Localizations.isLocalSubalgebra_localizationAt hQ''
  have hdom := dominates_locAt_of_idealSet_inter hQ hQ'' hBB htr
  have hNO : N.etaleRing ≤ localizationAt B'' Q'' := le_trans hNA hdom.1
  have hN₁O : N₁.etaleRing ≤ localizationAt B'' Q'' := le_trans hN₁B (LogCharts.UnitParts.le_localization B'' Q'')
  have hxO : Dominates (localizationAt B'' Q'') (Statement.mapToExtension K x) :=
    ⟨le_trans hQx.1 hdom.1, fun y hy => hdom.2 (hQx.2 hy)⟩
  obtain ⟨W, hW, hYW⟩ := (hS.2.2.2.2.1.1 S.length le_rfl).1
  obtain ⟨N₂, hB₂, hN₂, hNN₂, hN₁N₂, hEt₂⟩ :=
    hRef h0 (S.coarseSpace S.length) ⟨W, hW, hYW⟩ N N₁ x (localizationAt B'' Q'') hO hNO hN₁O hxO hN hN₁
  have hNAfg : N.etaleRing.FG := InvariantIdeals.fg_of_isEtaleOver (N.isChart_piece.1.map _) ⟨N.piece_le_etaleRing, N.etale⟩
  have hKNA : K ≤ InvariantIdeals.fractionFieldIn N.etaleRing := le_fracE_of_isChart K N.isChart_piece N.piece_le_etaleRing
  have hPN : piGens K X π N.piece ⊆ N.etaleRing := fun y hy => N.piece_le_etaleRing (piGens_subset K X π N.piece hy)
  have hneN : ∃ f ∈ piGens K X π N.piece, f ≠ 0 := exists_ne_zero_mem_piGens_of_isChart h0 ff hYo N.isChart_piece N.spec_piece_subset
  obtain ⟨-, hgood, -, -⟩ := hL6d k E K hKE F N.etaleRing A' (piGens K X π N.piece) hNAfg hKNA hPN hneN hA'
    (piGens K X π N.piece) hPN (fun f hf => ⟨1, by rw [pow_one]; exact Submodule.subset_span hf⟩) N₂.etaleRing hEt₂ N₂.isIntegrallyClosed
  refine ⟨N₂, hN₂, InvariantIdeals.normalizationIn N₂.etaleRing (InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ InvariantIdeals.fractionFieldIn A'), by rw [hB₂]; exact hgood, ?_⟩
  have h1 : InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn N₂.etaleRing (InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ InvariantIdeals.fractionFieldIn A')) ≤
      InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ InvariantIdeals.fractionFieldIn A' := by
    unfold InvariantIdeals.fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact (Algebra.mem_inf.1 hy).2
  have h4 : InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N₂.etaleRing := by
    unfold InvariantIdeals.fractionFieldIn; exact IntermediateField.adjoin.mono _ _ _ hNN₂
  have h5 : InvariantIdeals.fractionFieldIn N₁.etaleRing ≤ InvariantIdeals.fractionFieldIn N₂.etaleRing := by
    unfold InvariantIdeals.fractionFieldIn; exact IntermediateField.adjoin.mono _ _ _ hN₁N₂
  exact h1.trans (sup_le le_sup_left (hfr.trans (sup_le (h4.trans le_sup_left)
    (hfrB.trans (sup_le (h5.trans le_sup_left) le_sup_right)))))

theorem lastStepListedPiece_of_commonEtaleRefinement (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hL1i : ChartFieldKummerForm K F X π) (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u})
    (hBr : InvariantLocalizationHasGoodCover K F X π) (hRef : CommonEtaleRefinement K F X π) (ff : FrameData K F X π) {V : Model k K}
    {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ResolvedListIsListedPiece K F X π ff V La af Mb S := by
  have hNE := nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 hKD ff hD hK
  exact lastStepListedPiece_of_fieldCriterionHypothesesAt_of_isKummerChartSystem K F X π h0 hKD hL2 hL0a ff hD hK hCP hS
    (fieldCriterionHypothesesAt_of_commonEtaleRefinement K F X π h0 hL1i hL6d hRef ff hD hK hCP hS hNE
      (resolutionCoverAt_of_invariantLocalizationHasGoodCover K F X π h0 hBr hCP.2.1 hS.2.2.2.1 hS.2.2.2.2.1))

end Foliation.AllRanks.Global.FieldCriterion

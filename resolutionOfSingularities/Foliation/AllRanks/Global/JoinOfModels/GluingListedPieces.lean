import Foliation.AllRanks.Global.JoinOfModels.GluedListUpperSide

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
  {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

def IsAllowedListedOpen (ff : LocalGoodness.FrameData K F X π) (G : ListedPiecesGluingData ff.model ff.β) (ch : GluingExponents) (U : Model k K) : Prop :=
  IsAllowedGluingOpen G ch U ∧ LocalGoodness.IsListedPiece ff U (G.gluedList ch).toDivList

def listedGluedOpen (ff : LocalGoodness.FrameData K F X π) (G : ListedPiecesGluingData ff.model ff.β) (ch : GluingExponents) : Model k K :=
  {R | ∃ U : Model k K, IsAllowedListedOpen ff G ch U ∧ R ∈ U}

theorem gluedList_isFrameList_of_isFrameOpen (hS : LocalGoodness.FoliationSetting K F X π) (ff : LocalGoodness.FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β)
    (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) {U : Model k K}
    (hU : IsOpenSubspace U (G.gluedModel ch)) (hT : ff.IsFrameOpen U) : LocalGoodness.IsFrameList ff U (G.gluedList ch).toDivList := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨hT, fun a => ⟨LocalGoodness.isCartierOn_mono (gluedList_isCartierOn_gluedModel ff.isNormalVariety hβ G hG ch hch a) hU,
    fun R hR hB => gluedList_isDivisorZeroAt_of_one_mem_pull ff.isNormalVariety hβ G hG ch hch a R (hU.1 hR) (by by_contra hc; exact hB hc),
    (gluedList_isEffectiveOn_gluedModel ff.isNormalVariety hβ G hG ch hch a).2.2.2⟩⟩

theorem listedGluedOpen_isListedPiece (hS : LocalGoodness.FoliationSetting K F X π) (hLoc : LocalGoodness.GoodStarKummerChartLocal K F X π)
    (ff : LocalGoodness.FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (ch : GluingExponents) (hch : G.IsAdmissible ch) : LocalGoodness.IsListedPiece ff (listedGluedOpen ff G ch) (G.gluedList ch).toDivList := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K ff.model ff.β ff.isNormalVariety hβ G hG).2 ch hch).2.2.2.2.1
  have hVo : IsOpenSubspace (listedGluedOpen ff G ch) (G.gluedModel ch) := ⟨fun R ⟨U, hU, hR⟩ => hU.1.1.1 hR, fun R ⟨U, hU, hR⟩ => by
    obtain ⟨A, hA, hRA, hAU⟩ := hU.1.1.2 R hR
    exact ⟨A, hA, hRA, fun R' hR' => ⟨U, hU, hAU hR'⟩⟩⟩
  have hT : ff.IsFrameOpen (listedGluedOpen ff G ch) := by
    by_cases hB : ff.residualLocus.Nonempty
    · refine ⟨G.gluedModel ch, fun _ => ⟨⟨G.gluingIdeal ch, hJst, rfl⟩, hVo, fun R ⟨U, hU, hR⟩ hnB => ?_⟩,
        fun h => absurd h hB.ne_empty⟩
      obtain ⟨W', hW'⟩ := hU.2.1.1
      exact (hW'.1 hB).2.2 R hR hnB
    · have hB0 : ff.residualLocus = ∅ := Set.not_nonempty_iff_eq_empty.1 hB
      refine ⟨ff.model, fun h => absurd h hB, fun _ => ⟨rfl, ⟨fun R ⟨U, hU, hR⟩ => ?_, fun R ⟨U, hU, hR⟩ => ?_⟩⟩⟩
      · obtain ⟨W', hW'⟩ := hU.2.1.1
        exact (hW'.2 hB0).2.1 hR
      · obtain ⟨A, hA, hRA, hAU⟩ := hU.1.1.2 R hR
        exact ⟨A, hA, hRA, fun R' hR' => ⟨U, hU, hAU hR'⟩⟩
  have hL := gluedList_isFrameList_of_isFrameOpen hS ff hβ G hG ch hch hVo hT
  refine ⟨hL, fun A h hAh => hLoc hS ff _ _ A h hL hAh fun R hR => ?_⟩
  obtain ⟨U, hU, hRU⟩ := hAh.2.1 hR
  obtain ⟨f, hfA, hfR, hfV⟩ := (ChartProperties.normalVarietyProperties k).basis hU.1.1 hRU hAh.1 hR
  exact ⟨f, hfA, hfR, hU.2.2 _ h (LocalGoodness.isTrivializedAffine_away_of_subset hAh hfA hfR.2.1 hfV
    fun a R' hR' => (hAh.2.2 a).2 R' (LocalGoodness.spec_away_le hAh.1 hfA hfR.2.1 hR'))⟩

theorem isListedPiece_of_le_lowerPart (hS : LocalGoodness.FoliationSetting K F X π) (hMono : LocalGoodness.ListedPieceOfDominates K F X π) (ff : LocalGoodness.FrameData K F X π)
    (hβ : IsCoherentIdeal ff.model ff.β) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (hLa : LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList) (ch : GluingExponents) (hch : G.IsAdmissible ch) {U : Model k K}
    (hU : IsOpenSubspace U (G.gluedModel ch)) (hUO : U ⊆ effectiveLocus ff.model G.presOneFifth.neg G.pieceA) :
    LocalGoodness.IsListedPiece ff U (G.gluedList ch).toDivList := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := ff.isNormalVariety
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hUSa : IsOpenSubspace U G.pieceA := ⟨fun R hR => (hUO hR).1, hU.2⟩
  have hLU := LocalGoodness.isListedPiece_restrict K F X π hS ff G.pieceA U _ hLa hUSa
  have hL := gluedList_isFrameList_of_isFrameOpen hS ff hβ G hG ch hch hU hLU.1.1
  have hcI := ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hva.1) hva.2.1.1 hG.1.1).1
  have hJC : LocalGoodness.IsCartierOn U (pullback ff.model G.blowupIdealA) :=
    LocalGoodness.isCartierOn_mono (isCartierOn_of_principal_ne_zero hva.1 hcI (fun R hR => by
      obtain ⟨g, hg⟩ := hva.2.2.1 R hR
      exact ⟨g, pull_generator_ne_zero hW hva.1 hva.2.1.1 hG.1.1 hR hg, hg⟩))
      ⟨fun R hR => hG.2.2.1.1 (hUO hR).1, hU.2⟩
  let D : Fin (G.listA.length + 1) → IdealSheaf k K := Fin.cons (pullback ff.model G.blowupIdealA) G.listA.ideal
  have hD : ∀ a, LocalGoodness.IsCartierOn U (D a) := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [D] using hJC
    · simp only [D, Fin.cons_succ]
      exact (hLU.1.2 i).1
  refine hMono hS ff U _ _ hLU hL fun y hy => ?_
  obtain ⟨A, hA, hyA, hAU, hgen⟩ := LocalGoodness.exists_chart_principal_divisors (ChartProperties.normalVarietyProperties k) D hD (hU.2 y hy) Finset.univ
  choose g hg0 hgD using fun a => hgen a (Finset.mem_univ a)
  have hj : ∀ R ∈ spec A, pullback ff.model G.blowupIdealA R = spanIn R {g 0} := fun R hR => by simpa [D] using hgD 0 R hR
  have hh : ∀ i, ∀ R ∈ spec A, G.listA.ideal i R = spanIn R {g i.succ} := fun i R hR => by
    simpa [D] using hgD i.succ R hR
  refine ⟨A, hyA, fun i => g i.succ, lowerLocalEquations G ch (g 0) (fun i => g i.succ), ⟨hA, hAU, fun i => ⟨hg0 _, hh i⟩⟩,
    ⟨hA, hAU, fun b => ⟨lowerLocalEquations_ne_zero G ch (hg0 0) (fun i => hg0 _) b, fun R hR =>
      gluedList_locallyGiven_on_lowerPart hW hβ G hG ch hch (hUO (hAU hR)) (hg0 0) (hj R hR) _ (fun i => hg0 _) (fun i => hh i R hR) b⟩⟩,
    fun i => ⟨ch.gluingExponent, hch.2.2.2.2.2.1, lowerExponents G ch i, fun R _ => ?_, fun b => dvd_lowerExponents_mul G ch i b⟩⟩
  exact congrArg (fun x => spanIn R {x}) (prod_lowerLocalEquations_zpow G ch (hg0 0) (fun i => g i.succ) i).symm

theorem isListedPiece_of_le_upperPart (hS : LocalGoodness.FoliationSetting K F X π) (hMono : LocalGoodness.ListedPieceOfDominates K F X π) (ff : LocalGoodness.FrameData K F X π)
    (hβ : IsCoherentIdeal ff.model ff.β) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (hLb : LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList) (ch : GluingExponents) (hch : G.IsAdmissible ch) {U : Model k K}
    (hU : IsOpenSubspace U (G.gluedModel ch)) (hUO : U ⊆ effectiveLocus ff.model G.presFourFifths G.pieceB) :
    LocalGoodness.IsListedPiece ff U (G.gluedList ch).toDivList := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := ff.isNormalVariety
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hUSb : IsOpenSubspace U G.pieceB := ⟨fun R hR => (hUO hR).1, hU.2⟩
  have hLU := LocalGoodness.isListedPiece_restrict K F X π hS ff G.pieceB U _ hLb hUSb
  have hL := gluedList_isFrameList_of_isFrameOpen hS ff hβ G hG ch hch hU hLU.1.1
  have hcI := ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hvb.1) hvb.2.1.1 hG.2.1.1).1
  have hJC : LocalGoodness.IsCartierOn U (pullback ff.model G.blowupIdealB) :=
    LocalGoodness.isCartierOn_mono (isCartierOn_of_principal_ne_zero hvb.1 hcI (fun R hR => by
      obtain ⟨g, hg⟩ := hvb.2.2.1 R hR
      exact ⟨g, pull_generator_ne_zero hW hvb.1 hvb.2.1.1 hG.2.1.1 hR hg, hg⟩))
      ⟨fun R hR => hG.2.2.2.1.1 (hUO hR).1, hU.2⟩
  let D : Fin (G.listB.length + 1) → IdealSheaf k K := Fin.cons (pullback ff.model G.blowupIdealB) G.listB.ideal
  have hD : ∀ a, LocalGoodness.IsCartierOn U (D a) := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [D] using hJC
    · simp only [D, Fin.cons_succ]
      exact (hLU.1.2 i).1
  refine hMono hS ff U _ _ hLU hL fun y hy => ?_
  obtain ⟨A, hA, hyA, hAU, hgen⟩ := LocalGoodness.exists_chart_principal_divisors (ChartProperties.normalVarietyProperties k) D hD (hU.2 y hy) Finset.univ
  choose g hg0 hgD using fun a => hgen a (Finset.mem_univ a)
  have hj : ∀ R ∈ spec A, pullback ff.model G.blowupIdealB R = spanIn R {g 0} := fun R hR => by simpa [D] using hgD 0 R hR
  have hh : ∀ i, ∀ R ∈ spec A, G.listB.ideal i R = spanIn R {g i.succ} := fun i R hR => by
    simpa [D] using hgD i.succ R hR
  refine ⟨A, hyA, fun i => g i.succ, upperLocalEquations G ch (g 0) (fun i => g i.succ), ⟨hA, hAU, fun i => ⟨hg0 _, hh i⟩⟩,
    ⟨hA, hAU, fun b => ⟨upperLocalEquations_ne_zero G ch (hg0 0) (fun i => hg0 _) b, fun R hR =>
      gluedList_locallyGiven_on_upperPart hW hβ G hG ch hch (hUO (hAU hR)) (hg0 0) (hj R hR) _ (fun i => hg0 _) (fun i => hh i R hR) b⟩⟩,
    fun i => ⟨ch.gluingExponent, hch.2.2.2.2.2.1, upperExponents G ch i, fun R _ => ?_, fun b => dvd_upperExponents_mul G ch i b⟩⟩
  exact congrArg (fun x => spanIn R {x}) (prod_upperLocalEquations_zpow G ch (hg0 0) (fun i => g i.succ) i).symm

variable (K F X π) in

def MidCentredInListedOpen : Prop :=
  LocalGoodness.FoliationSetting K F X π → ∀ ff : LocalGoodness.FrameData K F X π, IsCoherentIdeal ff.model ff.β → ∀ G : ListedPiecesGluingData ff.model ff.β,
    G.IsValid → LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList → LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList →
    ∀ ch : GluingExponents, G.IsAdmissible ch → ∀ w ∈ G.window, ∃ U : Model k K, IsAllowedListedOpen ff G ch U ∧ ∃ R ∈ U, w.pt.HasCenter R

theorem listedPiecesGlueRel_of_kummerLocal_of_mono_of_midCentred [CharZero k] (hLoc : LocalGoodness.GoodStarKummerChartLocal K F X π) (hMono : LocalGoodness.ListedPieceOfDominates K F X π) (hAb : MidCentredInListedOpen K F X π)
    (hS : LocalGoodness.FoliationSetting K F X π) (ff : LocalGoodness.FrameData K F X π) :
    ListedPiecesGlueRel ff.model ff.β (fun V La => LocalGoodness.IsListedPiece ff V La.toDivList) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro _ hβ G hG ha hb ch hch
  have hW := ff.isNormalVariety
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hC6 := isGluedOpen_gluedOpen hW hβ G hG ch hch
  have hsub6 : listedGluedOpen ff G ch ⊆ gluedOpen G ch := fun R ⟨U, hU, hR⟩ => ⟨U, hU.1, hR⟩
  have hVo : IsOpenSubspace (listedGluedOpen ff G ch) (G.gluedModel ch) := ⟨fun R ⟨U, hU, hR⟩ => hU.1.1.1 hR, fun R ⟨U, hU, hR⟩ => by
    obtain ⟨A, hA, hRA, hAU⟩ := hU.1.1.2 R hR
    exact ⟨A, hA, hRA, fun R' hR' => ⟨U, hU, hAU hR'⟩⟩⟩
  refine ⟨listedGluedOpen ff G ch, ⟨hVo, fun w hw hψ => ?_, fun w hw hψ => ?_, fun w hw => ?_, fun R ⟨U, hU, hR⟩ => ?_,
    fun J hJ hJa hJb R hR => hC6.2.2.2.2.2.1 J hJ hJa hJb R (hsub6 hR), fun p p' hpa hpb => ?_,
    gluedList_isEffectiveOn_gluedModel hW hβ G hG ch hch⟩, listedGluedOpen_isListedPiece hS hLoc ff hβ G hG ch hch⟩
  · obtain ⟨R, hR, hc, U, hU, hRU, hUO⟩ := exists_open_nhd_in_lowerPart_of_psi_le hW hβ G hG ch hch w hw hψ
    refine ⟨R, ⟨U, ⟨⟨hU, Or.inl ⟨fun x hx => (hUO hx).1, hU.2⟩⟩, isListedPiece_of_le_lowerPart hS hMono ff hβ G hG ha ch hch hU hUO⟩, hRU⟩,
      hc, fun R' hR' hc' => ?_⟩
    exact (ChartProperties.valuationPointAxioms k).cen_uniq hva.1 (hSa.1 hR') (hSa.1 hR) hc' hc
  · obtain ⟨R, hR, hc, U, hU, hRU, hUO⟩ := exists_open_nhd_in_upperPart_of_le_psi hW hβ G hG ch hch w hw hψ
    refine ⟨R, ⟨U, ⟨⟨hU, Or.inr (Or.inl ⟨fun x hx => (hUO hx).1, hU.2⟩)⟩, isListedPiece_of_le_upperPart hS hMono ff hβ G hG hb ch hch hU hUO⟩,
      hRU⟩, hc, fun R' hR' hc' => ?_⟩
    exact (ChartProperties.valuationPointAxioms k).cen_uniq hvb.1 (hSb.1 hR') (hSb.1 hR) hc' hc
  · obtain ⟨U, hU, R, hRU, hc⟩ := hAb hS ff hβ G hG ha hb ch hch w hw
    exact ⟨R, ⟨U, hU, hRU⟩, hc⟩
  · exact ⟨U, ⟨fun x hx => ⟨U, hU, hx⟩, hU.1.1.2⟩, hR, hU.1.2⟩
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hC6.2.2.2.2.2.2.1 p p' hpa hpb
    exact ⟨⟨h1, fun R hR => h2 R (hsub6 hR)⟩, ⟨h3, fun R hR => h4 R (hsub6 hR)⟩, h5⟩

end

theorem listedPiecesGlue_of_kummerLocal_of_mono_of_midCentred
    (h : ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
      LocalGoodness.GoodStarKummerChartLocal K F X π ∧ LocalGoodness.ListedPieceOfDominates K F X π ∧ MidCentredInListedOpen K F X π) : ListedPiecesGlue.{u} := by
  intro k E _ _ _ _ K F X π hS ff
  obtain ⟨h1, h2, h3⟩ := h k E K F X π
  exact listedPiecesGlueRel_of_kummerLocal_of_mono_of_midCentred h1 h2 h3 hS ff

end

end Foliation.AllRanks.Global.JoinOfModels

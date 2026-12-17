import Foliation.AllRanks.Global.JoinOfModels.GluedListEquationsAtPoint

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
  {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_listedOpen_near_centre_of_le (hS : LocalGoodness.FoliationSetting K F X π) (h3a : LocalGoodness.NormalizedBlowupOfListedPiece K F X π)
    (hMono : LocalGoodness.ListedPieceOfDominates K F X π) (hR7 : GluingIdealIsInvariant K F X π) (ff : LocalGoodness.FrameData K F X π)
    (hβ : IsCoherentIdeal ff.model ff.β) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (hLa : LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList) (hLb : LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList)
    (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus ff.model ff.β) (hw : w ∈ G.window)
    (hψ : G.ψ w ≤ (G.windowStart : ℝ) + 3 / 5) :
    ∃ U : Model k K, IsAllowedListedOpen ff G ch U ∧ ∃ R ∈ U, w.pt.HasCenter R := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := ff.isNormalVariety
  have hJst := ((admissibleGluingExponentsExist k K ff.model ff.β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hJa : IsFrameSupportedIdeal ff.model ff.β G.blowupIdealA := hG.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  obtain ⟨A₀, hA₀, ⟨R', hRA₀, hc'⟩, hUW, hUO, hIa, hID⟩ := exists_chart_mixedIdealA_eq_near_centre hW hβ G hG ch hch w hw hψ
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup ff.model G.blowupIdealA) := (ChartProperties.normalVarietyProperties k).inter hSa hSb
  have hOSa : IsOpenSubspace (G.pieceA ∩ G.pieceB) G.pieceA := ⟨Set.inter_subset_left, hOa.2⟩
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -⟩ := hUO.1 hRA₀
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hOa ⟨R₀, hR₀⟩
  have hOW : LiesOver (G.pieceA ∩ G.pieceB) ff.model := fun R hR => hva.2.1.1 R (hOa.1 hR)
  have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hOv) hOW hJst.1
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hcI.1
  have hOstW : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback ff.model (G.gluingIdeal ch))) ff.model := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    obtain ⟨RW', hRW', hdW'⟩ := hOW R₂ hR₂
    exact ⟨RW', hRW', Seeing.dominates_trans hd₂ hdW'⟩
  refine ⟨spec A₀, ⟨⟨hUW, Or.inr (Or.inr ⟨G.pieceA ∩ G.pieceB, pullback ff.model (G.gluingIdeal ch), hOSa, hcI.1,
    hcI.2.1 ff.β hJst.2, hUO⟩)⟩, ?_⟩, R', hRA₀, hc'⟩
  have hB : ff.residualLocus.Nonempty := nonempty_B_of_LT ff hβ w
  have hLO := LocalGoodness.isListedPiece_restrict K F X π hS ff G.pieceA (G.pieceA ∩ G.pieceB) _ hLa hOSa
  have hInv := hR7 hS ff hβ G hG hLa hLb ch hch
  have hLOst := (h3a hS ff (G.pieceA ∩ G.pieceB) _ (pullback ff.model (G.gluingIdeal ch)) hB hLO hcI.1 (hcI.2.1 ff.β hJst.2) hInv).1
  have hLU := LocalGoodness.isListedPiece_restrict K F X π hS ff _ (spec A₀) _ hLOst hUO
  have hL := gluedList_isFrameList_of_isFrameOpen hS ff hβ G hG ch hch hUW hLU.1.1
  have hJaC : LocalGoodness.IsCartierOn (spec A₀) (pullback ff.model G.blowupIdealA) := by
    refine LocalGoodness.isCartierOn_mono (isCartierOn_of_principal_ne_zero hvO.1
      ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hvO.1) hOstW hJa.1).1 fun R hR => ?_) hUO
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨e, he⟩ := principal_pull_of_dominates hW hva.1 hva.2.1.1 (hOa.1 hR₂) hRl hd₂ (hva.2.2.1 R₂ (hOa.1 hR₂))
    exact ⟨e, pull_generator_ne_zero hW hvO.1 hOstW hJa.1 hR he, he⟩
  refine hMono hS ff (spec A₀) _ _ hLU hL fun y hy => ?_
  let D : Fin ((G.listA.length + 1) + (G.gluedList ch).length) → IdealSheaf k K :=
    Fin.append (Fin.cons (pullback ff.model G.blowupIdealA) (fun i => pullback (G.pieceA ∩ G.pieceB) (G.listA.ideal i))) (G.gluedList ch).ideal
  have hD : ∀ a, LocalGoodness.IsCartierOn (spec A₀) (D a) := by
    intro a
    refine Fin.addCases (fun a' => ?_) (fun b => ?_) a
    · refine Fin.cases ?_ (fun i => ?_) a'
      · simp only [D, Fin.append_left, Fin.cons_zero]
        exact hJaC
      · simp only [D, Fin.append_left, Fin.cons_succ]
        exact (hLU.1.2 i).1
    · simp only [D, Fin.append_right]
      exact (hL.2 b).1
  obtain ⟨A, hA, hyA, hAU, hgen⟩ :=
    LocalGoodness.exists_chart_principal_divisors (ChartProperties.normalVarietyProperties k) D hD ⟨A₀, hA₀, hy, subset_rfl⟩ Finset.univ
  choose g hg0 hgD using fun a => hgen a (Finset.mem_univ a)
  have hj : ∀ R ∈ spec A, pullback ff.model G.blowupIdealA R = spanIn R {g (Fin.castAdd (G.gluedList ch).length 0)} := fun R hR => by
    have := hgD (Fin.castAdd (G.gluedList ch).length 0) R hR
    simp only [D, Fin.append_left, Fin.cons_zero] at this
    exact this
  have hh : ∀ i : Fin G.listA.length, ∀ R ∈ spec A,
      pullback (G.pieceA ∩ G.pieceB) (G.listA.ideal i) R = spanIn R {g (Fin.castAdd (G.gluedList ch).length i.succ)} := fun i R hR => by
    have := hgD (Fin.castAdd (G.gluedList ch).length i.succ) R hR
    simp only [D, Fin.append_left, Fin.cons_succ] at this
    exact this
  have hst : ∀ b : Fin (G.gluedList ch).length, ∀ R ∈ spec A, (G.gluedList ch).ideal b R = spanIn R {g (Fin.natAdd (G.listA.length + 1) b)} :=
    fun b R hR => by
      have := hgD (Fin.natAdd (G.listA.length + 1) b) R hR
      simp only [D, Fin.append_right] at this
      exact this
  have hj0 : g (Fin.castAdd (G.gluedList ch).length 0) ≠ 0 := hg0 _
  have idt := fun R (hR : R ∈ spec A) => cartierQuotient_mixedIdealA_eq_span_pow hW hβ G hG ch hch (hUW.1 (hAU hR)) (hUO.1 (hAU hR))
    (hIa R (hAU hR)) (fun i => hID i R (hAU hR)) hj0 (hj R hR)
  refine ⟨A, hyA, fun i => g (Fin.castAdd (G.gluedList ch).length i.succ),
    overlapEquationsA G ch (g (Fin.castAdd (G.gluedList ch).length 0)) (fun i => g (Fin.castAdd (G.gluedList ch).length i.succ))
      (fun i => g (Fin.natAdd (G.listA.length + 1) (Fin.castAdd 2 (Fin.natAdd G.listA.length i))))
      (g (Fin.natAdd (G.listA.length + 1) (Fin.natAdd (G.listA.length + G.listB.length) 1))),
    ⟨hA, hAU, fun i => ⟨hg0 _, hh i⟩⟩, ⟨hA, hAU, fun b => ?_⟩,
    fun i => ⟨ch.gluingExponent, hch.2.2.2.2.2.1, lowerExponents G ch i, fun R _ => ?_, fun b => dvd_lowerExponents_mul G ch i b⟩⟩
  · refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
    · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
      · simp only [overlapEquationsA, Fin.append_left]
        refine ⟨pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hj0) (hg0 _)), fun R hR => ?_⟩
        have := (idt R hR).2 i _ (hg0 _) (hh i R hR)
        simpa [EffectiveDivisorList.toDivList, ListedPiecesGluingData.gluedList, Fin.append_left] using this
      · simp only [overlapEquationsA, Fin.append_left, Fin.append_right]
        exact ⟨hg0 _, fun R hR => hst _ R hR⟩
    · fin_cases b'
      · refine ⟨by simp [overlapEquationsA, hj0], fun R hR => ?_⟩
        have := (idt R hR).1
        simpa [EffectiveDivisorList.toDivList, ListedPiecesGluingData.gluedList, overlapEquationsA] using this
      · refine ⟨by simpa [overlapEquationsA] using hg0 _, fun R hR => ?_⟩
        have := hst (Fin.natAdd (G.listA.length + G.listB.length) 1) R hR
        simpa [EffectiveDivisorList.toDivList, overlapEquationsA] using this
  · exact congrArg (fun x => spanIn R {x}) (prod_overlapEquationsA_pow_lowerExponents G ch hj0 (fun i => g (Fin.castAdd (G.gluedList ch).length i.succ))
      (fun i => g (Fin.natAdd (G.listA.length + 1) (Fin.castAdd 2 (Fin.natAdd G.listA.length i))))
      (g (Fin.natAdd (G.listA.length + 1) (Fin.natAdd (G.listA.length + G.listB.length) 1))) i).symm

theorem exists_listedOpen_near_centre_of_ge (hS : LocalGoodness.FoliationSetting K F X π) (h3a : LocalGoodness.NormalizedBlowupOfListedPiece K F X π)
    (hMono : LocalGoodness.ListedPieceOfDominates K F X π) (hR7 : GluingIdealIsInvariant K F X π) (ff : LocalGoodness.FrameData K F X π)
    (hβ : IsCoherentIdeal ff.model ff.β) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (hLa : LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList) (hLb : LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList)
    (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus ff.model ff.β) (hw : w ∈ G.window)
    (hψ : (G.windowStart : ℝ) + 2 / 5 ≤ G.ψ w) :
    ∃ U : Model k K, IsAllowedListedOpen ff G ch U ∧ ∃ R ∈ U, w.pt.HasCenter R := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := ff.isNormalVariety
  have hJst := ((admissibleGluingExponentsExist k K ff.model ff.β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hJa : IsFrameSupportedIdeal ff.model ff.β G.blowupIdealA := hG.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hJb : IsFrameSupportedIdeal ff.model ff.β G.blowupIdealB := hG.2.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  obtain ⟨A₀, hA₀, ⟨R', hRA₀, hc'⟩, hUW, hUO, hIa, hID⟩ := exists_chart_mixedIdealB_eq_near_centre hW hβ G hG ch hch w hw hψ
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup ff.model G.blowupIdealA) := (ChartProperties.normalVarietyProperties k).inter hSa hSb
  have hOSa : IsOpenSubspace (G.pieceA ∩ G.pieceB) G.pieceA := ⟨Set.inter_subset_left, hOa.2⟩
  have hOSb : IsOpenSubspace (G.pieceA ∩ G.pieceB) G.pieceB := ⟨Set.inter_subset_right, hOa.2⟩
  have hOb : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup ff.model G.blowupIdealB) := ⟨fun R hR => hSb.1 hR.2, hOa.2⟩
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, -⟩ := hUO.1 hRA₀
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hOa ⟨R₀, hR₀⟩
  have hOW : LiesOver (G.pieceA ∩ G.pieceB) ff.model := fun R hR => hva.2.1.1 R (hOa.1 hR)
  have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hOv) hOW hJst.1
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hcI.1
  have hOstW : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback ff.model (G.gluingIdeal ch))) ff.model := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    obtain ⟨RW', hRW', hdW'⟩ := hOW R₂ hR₂
    exact ⟨RW', hRW', Seeing.dominates_trans hd₂ hdW'⟩
  refine ⟨spec A₀, ⟨⟨hUW, Or.inr (Or.inr ⟨G.pieceA ∩ G.pieceB, pullback ff.model (G.gluingIdeal ch), hOSa, hcI.1,
    hcI.2.1 ff.β hJst.2, hUO⟩)⟩, ?_⟩, R', hRA₀, hc'⟩
  have hB : ff.residualLocus.Nonempty := nonempty_B_of_LT ff hβ w
  have hLO := LocalGoodness.isListedPiece_restrict K F X π hS ff G.pieceB (G.pieceA ∩ G.pieceB) _ hLb hOSb
  have hInv := hR7 hS ff hβ G hG hLa hLb ch hch
  have hLOst := (h3a hS ff (G.pieceA ∩ G.pieceB) _ (pullback ff.model (G.gluingIdeal ch)) hB hLO hcI.1 (hcI.2.1 ff.β hJst.2) hInv).1
  have hLU := LocalGoodness.isListedPiece_restrict K F X π hS ff _ (spec A₀) _ hLOst hUO
  have hL := gluedList_isFrameList_of_isFrameOpen hS ff hβ G hG ch hch hUW hLU.1.1
  have hJaC : LocalGoodness.IsCartierOn (spec A₀) (pullback ff.model G.blowupIdealB) := by
    refine LocalGoodness.isCartierOn_mono (isCartierOn_of_principal_ne_zero hvO.1
      ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hvO.1) hOstW hJb.1).1 fun R hR => ?_) hUO
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨e, he⟩ := principal_pull_of_dominates hW hvb.1 hvb.2.1.1 (hOb.1 hR₂) hRl hd₂ (hvb.2.2.1 R₂ (hOb.1 hR₂))
    exact ⟨e, pull_generator_ne_zero hW hvO.1 hOstW hJb.1 hR he, he⟩
  refine hMono hS ff (spec A₀) _ _ hLU hL fun y hy => ?_
  let D : Fin ((G.listB.length + 1) + (G.gluedList ch).length) → IdealSheaf k K :=
    Fin.append (Fin.cons (pullback ff.model G.blowupIdealB) (fun i => pullback (G.pieceA ∩ G.pieceB) (G.listB.ideal i))) (G.gluedList ch).ideal
  have hD : ∀ a, LocalGoodness.IsCartierOn (spec A₀) (D a) := by
    intro a
    refine Fin.addCases (fun a' => ?_) (fun b => ?_) a
    · refine Fin.cases ?_ (fun i => ?_) a'
      · simp only [D, Fin.append_left, Fin.cons_zero]
        exact hJaC
      · simp only [D, Fin.append_left, Fin.cons_succ]
        exact (hLU.1.2 i).1
    · simp only [D, Fin.append_right]
      exact (hL.2 b).1
  obtain ⟨A, hA, hyA, hAU, hgen⟩ :=
    LocalGoodness.exists_chart_principal_divisors (ChartProperties.normalVarietyProperties k) D hD ⟨A₀, hA₀, hy, subset_rfl⟩ Finset.univ
  choose g hg0 hgD using fun a => hgen a (Finset.mem_univ a)
  have hj : ∀ R ∈ spec A, pullback ff.model G.blowupIdealB R = spanIn R {g (Fin.castAdd (G.gluedList ch).length 0)} := fun R hR => by
    have := hgD (Fin.castAdd (G.gluedList ch).length 0) R hR
    simp only [D, Fin.append_left, Fin.cons_zero] at this
    exact this
  have hh : ∀ i : Fin G.listB.length, ∀ R ∈ spec A,
      pullback (G.pieceA ∩ G.pieceB) (G.listB.ideal i) R = spanIn R {g (Fin.castAdd (G.gluedList ch).length i.succ)} := fun i R hR => by
    have := hgD (Fin.castAdd (G.gluedList ch).length i.succ) R hR
    simp only [D, Fin.append_left, Fin.cons_succ] at this
    exact this
  have hst : ∀ b : Fin (G.gluedList ch).length, ∀ R ∈ spec A, (G.gluedList ch).ideal b R = spanIn R {g (Fin.natAdd (G.listB.length + 1) b)} :=
    fun b R hR => by
      have := hgD (Fin.natAdd (G.listB.length + 1) b) R hR
      simp only [D, Fin.append_right] at this
      exact this
  have hj0 : g (Fin.castAdd (G.gluedList ch).length 0) ≠ 0 := hg0 _
  have idt := fun R (hR : R ∈ spec A) => cartierQuotient_mixedIdealB_eq_span_pow hW hβ G hG ch hch (hUW.1 (hAU hR)) (hUO.1 (hAU hR))
    (hIa R (hAU hR)) (fun i => hID i R (hAU hR)) hj0 (hj R hR)
  refine ⟨A, hyA, fun i => g (Fin.castAdd (G.gluedList ch).length i.succ),
    overlapEquationsB G ch (g (Fin.castAdd (G.gluedList ch).length 0)) (fun i => g (Fin.castAdd (G.gluedList ch).length i.succ))
      (fun i => g (Fin.natAdd (G.listB.length + 1) (Fin.castAdd 2 (Fin.castAdd G.listB.length i))))
      (g (Fin.natAdd (G.listB.length + 1) (Fin.natAdd (G.listA.length + G.listB.length) 0))),
    ⟨hA, hAU, fun i => ⟨hg0 _, hh i⟩⟩, ⟨hA, hAU, fun b => ?_⟩,
    fun i => ⟨ch.gluingExponent, hch.2.2.2.2.2.1, upperExponents G ch i, fun R _ => ?_, fun b => dvd_upperExponents_mul G ch i b⟩⟩
  · refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
    · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
      · simp only [overlapEquationsB, Fin.append_left]
        exact ⟨hg0 _, fun R hR => hst _ R hR⟩
      · simp only [overlapEquationsB, Fin.append_left, Fin.append_right]
        refine ⟨pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hj0) (hg0 _)), fun R hR => ?_⟩
        have := (idt R hR).2 i _ (hg0 _) (hh i R hR)
        simpa [EffectiveDivisorList.toDivList, ListedPiecesGluingData.gluedList, Fin.append_left, Fin.append_right] using this
    · fin_cases b'
      · refine ⟨by simpa [overlapEquationsB] using hg0 _, fun R hR => ?_⟩
        have := hst (Fin.natAdd (G.listA.length + G.listB.length) 0) R hR
        simpa [EffectiveDivisorList.toDivList, overlapEquationsB] using this
      · refine ⟨by simp [overlapEquationsB, hj0], fun R hR => ?_⟩
        have := (idt R hR).1
        simpa [EffectiveDivisorList.toDivList, ListedPiecesGluingData.gluedList, overlapEquationsB] using this
  · exact congrArg (fun x => spanIn R {x}) (prod_overlapEquationsB_pow_upperExponents G ch hj0 (fun i => g (Fin.castAdd (G.gluedList ch).length i.succ))
      (fun i => g (Fin.natAdd (G.listB.length + 1) (Fin.castAdd 2 (Fin.castAdd G.listB.length i))))
      (g (Fin.natAdd (G.listB.length + 1) (Fin.natAdd (G.listA.length + G.listB.length) 0))) i).symm

end

end

end Foliation.AllRanks.Global.JoinOfModels

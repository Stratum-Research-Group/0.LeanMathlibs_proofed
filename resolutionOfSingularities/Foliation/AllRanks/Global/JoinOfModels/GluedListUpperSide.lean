import Foliation.AllRanks.Global.JoinOfModels.GluedListLowerSide

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem upperOrder_dvd_ordersLcm {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (i : Fin G.listB.length) : G.listB.order i ∣ G.ordersLcm :=
  dvd_foldr_lcm _ _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))

def upperLocalEquations {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (j : K) (h : Fin G.listB.length → K) :
    Fin (G.gluedList ch).length → K :=
  Fin.append (Fin.append (fun _ => (1 : K)) (fun i => (j ^ ch.closureExponent * h i) ^ ch.gluingExponent)) ![1, j ^ ch.gluingExponent]

def upperExponents {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (i : Fin G.listB.length) :
    Fin (G.gluedList ch).length → ℤ :=
  Fin.append (Fin.append (fun _ => 0) (fun i' => if i' = i then 1 else 0)) ![0, -(ch.closureExponent : ℤ)]

theorem upperLocalEquations_ne_zero {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    {h : Fin G.listB.length → K} (hh0 : ∀ i, h i ≠ 0) (b : Fin (G.gluedList ch).length) : upperLocalEquations G ch j h b ≠ 0 := by
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
    · simp only [upperLocalEquations, Fin.append_left]
      exact one_ne_zero
    · simp only [upperLocalEquations, Fin.append_left, Fin.append_right]
      exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hj0) (hh0 i))
  · fin_cases b'
    · simp [upperLocalEquations]
    · simp [upperLocalEquations, hj0]

theorem prod_upperLocalEquations_zpow {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    (h : Fin G.listB.length → K) (i : Fin G.listB.length) :
    ∏ b : Fin (G.listA.length + G.listB.length + 2), upperLocalEquations G ch j h b ^ upperExponents G ch i b = h i ^ ch.gluingExponent := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [upperLocalEquations, upperExponents, Fin.append_left, Fin.append_right, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, one_zpow, Finset.prod_const_one, one_mul, zpow_zero]
  rw [Finset.prod_eq_single i (fun x _ hx => by rw [if_neg hx, zpow_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, zpow_one, zpow_neg, zpow_natCast]
  have hjn : j ^ ch.gluingExponent ≠ 0 := pow_ne_zero _ hj0
  field_simp
  ring

theorem dvd_upperExponents_mul {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (i : Fin G.listB.length)
    (b : Fin (G.gluedList ch).length) : ((G.listB.order i * ch.gluingExponent : ℕ) : ℤ) ∣ upperExponents G ch i b * ((G.gluedList ch).order b : ℤ) := by
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i' => ?_) (fun i' => ?_) b'
    · simp only [upperExponents, ListedPiecesGluingData.gluedList, Fin.append_left, zero_mul]
      exact dvd_zero _
    · simp only [upperExponents, ListedPiecesGluingData.gluedList, Fin.append_left, Fin.append_right]
      by_cases hi : i' = i
      · subst hi
        rw [if_pos rfl, one_mul]
        exact ⟨1, by push_cast; ring⟩
      · rw [if_neg hi, zero_mul]
        exact dvd_zero _
  · fin_cases b'
    · simp [upperExponents, ListedPiecesGluingData.gluedList]
    · simp only [upperExponents, ListedPiecesGluingData.gluedList, Fin.append_right]
      obtain ⟨q, hq⟩ := upperOrder_dvd_ordersLcm G i
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
      rw [hq]
      exact ⟨-(ch.closureExponent : ℤ) * q, by push_cast; ring⟩

theorem gluedList_locallyGiven_on_upperPart {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) {R : Subalgebra k K}
    (hR : R ∈ effectiveLocus W G.presFourFifths G.pieceB) {j : K} (hj0 : j ≠ 0) (hj : pullback W G.blowupIdealB R = spanIn R {j})
    (h : Fin G.listB.length → K) (hh0 : ∀ i, h i ≠ 0) (hh : ∀ i, G.listB.ideal i R = spanIn R {h i}) :
    ∀ b, (G.gluedList ch).ideal b R = spanIn R {upperLocalEquations G ch j h b} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have htube := (gluingIdeal_principal_on_upperPart hW hβ G hG ch hch).1
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hSb := hG.2.2.2.1
  have hLb := hG.2.2.2.2.2.1
  obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hOW : LiesOver (normalizedBlowup W G.blowupIdealB) W := hvb.2.1.1
  have hRS : R ∈ G.pieceB := hR.1
  have hRb : R ∈ normalizedBlowup W G.blowupIdealB := hSb.1 hRS
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w := fun w hc => by
    have hw : w ∈ tube W β (effectiveLocus W G.presFourFifths G.pieceB) := ⟨R, hR, hc⟩
    rw [htube] at hw
    exact hw.2
  obtain ⟨pna, pda, pnb, pdb⟩ := hpr R (Or.inr hRS)
  obtain ⟨s, hs⟩ := pdb
  have hs0 : s ≠ 0 := pull_generator_ne_zero hW hvb.1 hOW hdb.1 hRb hs
  have hSbv : IsNormalVariety G.pieceB := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hSb ⟨R, hRS⟩
  have heqa : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W (G.numeratorA ch) w.pt = negLogIdealNorm W (G.denominatorA ch) w.pt := fun w hc => by
    have e := (hval w).1
    rw [max_eq_left (by linarith [hψ w hc]), mul_zero] at e
    linarith
  have hAct : ∀ i, cartierQuotient W (G.mixedMemberIdealB ch i) (G.denominatorB ch) R = spanIn R {(j ^ ch.closureExponent * h i) ^ ch.gluingExponent} := fun i => by
    have hx : pullback W (G.closureIdealB ch i) R = spanIn R {j ^ ch.closureExponent * h i} := by
      rw [(hB i).2 R hRb]
      refine FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj ch.closureExponent) ?_
      rw [closeUp_apply_of_mem hSbv (hLb i).1 hRS]
      exact hh i
    exact cartierQuotient_add_eq_span_pow_of_negLogIdealNorm_le hW hβ hvb.1 hOW (hB i).1 hdb hnb ch.gluingExponent hRb
      (mul_ne_zero (pow_ne_zero _ hj0) (hh0 i)) hs0 hx hs (fun w hc =>
        nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ (hB i).1 hdb _ ch.gluingExponent ch.valuationBound w _ (hval w).2
          (le_max_of_le_right (by linarith [hψ w hc])) ((hbd w).2.2.2 i))
  have hJb' : cartierQuotient W (G.mixedIdealB ch) (G.denominatorB ch) R = spanIn R {j ^ ch.gluingExponent} :=
    cartierQuotient_add_eq_span_pow_of_negLogIdealNorm_le hW hβ hvb.1 hOW hJb hdb hnb ch.gluingExponent hRb hj0 hs0 hj hs (fun w hc =>
      nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ hJb hdb _ ch.gluingExponent ch.valuationBound w _ (hval w).2
        (le_max_of_le_right (by linarith [hψ w hc])) (hbd w).2.1)
  have hPas : ∀ i, cartierQuotient W (G.mixedMemberIdealA ch i) (G.denominatorA ch) R = spanIn R {1} := fun i =>
    cartierQuotient_add_eq_span_one_of_negLogIdealNorm_eq hW hβ hvb.1 hOW (hA i).1 hda hna ch.gluingExponent hRb pda pna heqa
  have hJa' : cartierQuotient W (G.mixedIdealA ch) (G.denominatorA ch) R = spanIn R {1} :=
    cartierQuotient_add_eq_span_one_of_negLogIdealNorm_eq hW hβ hvb.1 hOW hJa hda hna ch.gluingExponent hRb pda pna heqa
  intro b
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
    · simp only [ListedPiecesGluingData.gluedList, upperLocalEquations, Fin.append_left]
      exact hPas i
    · simp only [ListedPiecesGluingData.gluedList, upperLocalEquations, Fin.append_left, Fin.append_right]
      exact hAct i
  · fin_cases b'
    · simpa [ListedPiecesGluingData.gluedList, upperLocalEquations] using hJa'
    · simpa [ListedPiecesGluingData.gluedList, upperLocalEquations] using hJb'

theorem exists_open_nhd_in_upperPart_of_le_psi {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∀ w ∈ tube W β G.pieceB, (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w →
      ∃ R ∈ G.pieceB, w.pt.HasCenter R ∧ ∃ U : Model k K, IsOpenSubspace U (G.gluedModel ch) ∧ R ∈ U ∧ U ⊆ effectiveLocus W G.presFourFifths G.pieceB := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hSb := hG.2.2.2.1
  obtain ⟨htube, hp⟩ := gluingIdeal_principal_on_upperPart hW hβ G hG ch hch
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hMs : SeesPresentation W β G.pieceB G.presFourFifths := (hG.2.2.2.2.2.2.1 (G.presFourFifths, G.presFourFifthsMin) (by simp [ListedPiecesGluingData.presentationPairs])).2.2.1
  have hOb : IsOpenSubspace (effectiveLocus W G.presFourFifths G.pieceB) (normalizedBlowup W G.blowupIdealB) :=
    GluingDivisorData.isOpenIn_posPart hW hvb.1 hvb.2.1.1 hSb hMs
  obtain ⟨ov, eq⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 hG.2.1.1 (by intro R hR; exact hSb.1 hR.1) hp
  intro w hw hψ
  have hw' : w ∈ tube W β (effectiveLocus W G.presFourFifths G.pieceB) := by rw [htube]; exact ⟨hw, hψ⟩
  obtain ⟨R, hR, hc⟩ := hw'
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  have e : R = R' := eq w.pt R R' hR hR' hc hc' (exists_dominated_nbl_of_le_psi hW hβ G hG ch hch w hR' hc' (by linarith))
  obtain ⟨U, hU, hRU, hUO⟩ := exists_open_nhd_subset_of_over hOb hvst.1 ov hR (by rw [e]; exact hR')
  exact ⟨R, hR.1, hc, U, hU, hRU, hUO⟩

end main

end

end Foliation.AllRanks.Global.JoinOfModels

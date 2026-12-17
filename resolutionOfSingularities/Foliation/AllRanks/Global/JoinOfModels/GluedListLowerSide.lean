import Foliation.AllRanks.Global.JoinOfModels.GluedListCartier

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

def lowerLocalEquations {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (j : K) (h : Fin G.listA.length → K) :
    Fin (G.gluedList ch).length → K :=
  Fin.append (Fin.append (fun i => (j ^ ch.closureExponent * h i) ^ ch.gluingExponent) (fun _ => (1 : K))) ![j ^ ch.gluingExponent, 1]

def lowerExponents {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (i : Fin G.listA.length) :
    Fin (G.gluedList ch).length → ℤ :=
  Fin.append (Fin.append (fun i' => if i' = i then 1 else 0) (fun _ => 0)) ![-(ch.closureExponent : ℤ), 0]

theorem lowerLocalEquations_ne_zero {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    {h : Fin G.listA.length → K} (hh0 : ∀ i, h i ≠ 0) (b : Fin (G.gluedList ch).length) : lowerLocalEquations G ch j h b ≠ 0 := by
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
    · simp only [lowerLocalEquations, Fin.append_left]
      exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hj0) (hh0 i))
    · simp only [lowerLocalEquations, Fin.append_left, Fin.append_right]
      exact one_ne_zero
  · fin_cases b'
    · simp [lowerLocalEquations, hj0]
    · simp [lowerLocalEquations]

theorem prod_lowerLocalEquations_zpow {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    (h : Fin G.listA.length → K) (i : Fin G.listA.length) :
    ∏ b : Fin (G.listA.length + G.listB.length + 2), lowerLocalEquations G ch j h b ^ lowerExponents G ch i b = h i ^ ch.gluingExponent := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [lowerLocalEquations, lowerExponents, Fin.append_left, Fin.append_right, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, one_zpow, Finset.prod_const_one, mul_one, zpow_zero]
  rw [Finset.prod_eq_single i (fun x _ hx => by rw [if_neg hx, zpow_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, zpow_one, zpow_neg, zpow_natCast]
  have hjn : j ^ ch.gluingExponent ≠ 0 := pow_ne_zero _ hj0
  field_simp
  ring

theorem dvd_lowerExponents_mul {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (i : Fin G.listA.length)
    (b : Fin (G.gluedList ch).length) : ((G.listA.order i * ch.gluingExponent : ℕ) : ℤ) ∣ lowerExponents G ch i b * ((G.gluedList ch).order b : ℤ) := by
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i' => ?_) (fun i' => ?_) b'
    · simp only [lowerExponents, ListedPiecesGluingData.gluedList, Fin.append_left]
      by_cases hi : i' = i
      · subst hi
        rw [if_pos rfl, one_mul]
        exact ⟨1, by push_cast; ring⟩
      · rw [if_neg hi, zero_mul]
        exact dvd_zero _
    · simp only [lowerExponents, ListedPiecesGluingData.gluedList, Fin.append_left, Fin.append_right, zero_mul]
      exact dvd_zero _
  · fin_cases b'
    · simp only [lowerExponents, ListedPiecesGluingData.gluedList, Fin.append_right]
      obtain ⟨q, hq⟩ := order_listA_dvd_ordersLcm G i
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hq]
      exact ⟨-(ch.closureExponent : ℤ) * q, by push_cast; ring⟩
    · simp [lowerExponents, ListedPiecesGluingData.gluedList]

theorem gluedList_locallyGiven_on_lowerPart {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) {R : Subalgebra k K}
    (hR : R ∈ effectiveLocus W G.presOneFifth.neg G.pieceA) {j : K} (hj0 : j ≠ 0) (hj : pullback W G.blowupIdealA R = spanIn R {j})
    (h : Fin G.listA.length → K) (hh0 : ∀ i, h i ≠ 0) (hh : ∀ i, G.listA.ideal i R = spanIn R {h i}) :
    ∀ b, (G.gluedList ch).ideal b R = spanIn R {lowerLocalEquations G ch j h b} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have htube := (gluingIdeal_principal_on_lowerPart hW hβ G hG ch hch).1
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hSa := hG.2.2.1
  have hLa := hG.2.2.2.2.1
  obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hOW : LiesOver (normalizedBlowup W G.blowupIdealA) W := hva.2.1.1
  have hRS : R ∈ G.pieceA := hR.1
  have hRa : R ∈ normalizedBlowup W G.blowupIdealA := hSa.1 hRS
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5 := fun w hc => by
    have hw : w ∈ tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) := ⟨R, hR, hc⟩
    rw [htube] at hw
    exact hw.2
  obtain ⟨pna, pda, pnb, pdb⟩ := hpr R (Or.inl hRS)
  obtain ⟨s, hs⟩ := pda
  have hs0 : s ≠ 0 := pull_generator_ne_zero hW hva.1 hOW hda.1 hRa hs
  have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa ⟨R, hRS⟩
  have heqb : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W (G.numeratorB ch) w.pt = negLogIdealNorm W (G.denominatorB ch) w.pt := fun w hc => by
    have e := (hval w).2
    rw [max_eq_left (by linarith [hψ w hc]), mul_zero] at e
    linarith
  have hAct : ∀ i, cartierQuotient W (G.mixedMemberIdealA ch i) (G.denominatorA ch) R = spanIn R {(j ^ ch.closureExponent * h i) ^ ch.gluingExponent} := fun i => by
    have hx : pullback W (G.closureIdealA ch i) R = spanIn R {j ^ ch.closureExponent * h i} := by
      rw [(hA i).2 R hRa]
      refine FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow hj ch.closureExponent) ?_
      rw [closeUp_apply_of_mem hSav (hLa i).1 hRS]
      exact hh i
    exact cartierQuotient_add_eq_span_pow_of_negLogIdealNorm_le hW hβ hva.1 hOW (hA i).1 hda hna ch.gluingExponent hRa
      (mul_ne_zero (pow_ne_zero _ hj0) (hh0 i)) hs0 hx hs (fun w hc =>
        nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ (hA i).1 hda _ ch.gluingExponent ch.valuationBound w _ (hval w).1
          (le_max_of_le_right (by linarith [hψ w hc])) ((hbd w).2.2.1 i))
  have hJa' : cartierQuotient W (G.mixedIdealA ch) (G.denominatorA ch) R = spanIn R {j ^ ch.gluingExponent} :=
    cartierQuotient_add_eq_span_pow_of_negLogIdealNorm_le hW hβ hva.1 hOW hJa hda hna ch.gluingExponent hRa hj0 hs0 hj hs (fun w hc =>
      nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ hJa hda _ ch.gluingExponent ch.valuationBound w _ (hval w).1
        (le_max_of_le_right (by linarith [hψ w hc])) (hbd w).1)
  have hPas : ∀ i, cartierQuotient W (G.mixedMemberIdealB ch i) (G.denominatorB ch) R = spanIn R {1} := fun i =>
    cartierQuotient_add_eq_span_one_of_negLogIdealNorm_eq hW hβ hva.1 hOW (hB i).1 hdb hnb ch.gluingExponent hRa pdb pnb heqb
  have hJb' : cartierQuotient W (G.mixedIdealB ch) (G.denominatorB ch) R = spanIn R {1} :=
    cartierQuotient_add_eq_span_one_of_negLogIdealNorm_eq hW hβ hva.1 hOW hJb hdb hnb ch.gluingExponent hRa pdb pnb heqb
  intro b
  refine Fin.addCases (m := G.listA.length + G.listB.length) (n := 2) (fun b' => ?_) (fun b' => ?_) b
  · refine Fin.addCases (m := G.listA.length) (n := G.listB.length) (fun i => ?_) (fun i => ?_) b'
    · simp only [ListedPiecesGluingData.gluedList, lowerLocalEquations, Fin.append_left]
      exact hAct i
    · simp only [ListedPiecesGluingData.gluedList, lowerLocalEquations, Fin.append_left, Fin.append_right]
      exact hPas i
  · fin_cases b'
    · simpa [ListedPiecesGluingData.gluedList, lowerLocalEquations] using hJa'
    · simpa [ListedPiecesGluingData.gluedList, lowerLocalEquations] using hJb'

theorem exists_open_nhd_in_lowerPart_of_psi_le {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∀ w ∈ tube W β G.pieceA, G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5 →
      ∃ R ∈ G.pieceA, w.pt.HasCenter R ∧ ∃ U : Model k K, IsOpenSubspace U (G.gluedModel ch) ∧ R ∈ U ∧
        U ⊆ effectiveLocus W G.presOneFifth.neg G.pieceA := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hSa := hG.2.2.1
  obtain ⟨htube, hp⟩ := gluingIdeal_principal_on_lowerPart hW hβ G hG ch hch
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hPs : SeesPresentation W β G.pieceA G.presOneFifth := (hG.2.2.2.2.2.2.1 (G.presOneFifth, G.presOneFifthMin) (by simp [ListedPiecesGluingData.presentationPairs])).2.1.1
  have hOa : IsOpenSubspace (effectiveLocus W G.presOneFifth.neg G.pieceA) (normalizedBlowup W G.blowupIdealA) :=
    GluingDivisorData.isOpenIn_posPart hW hva.1 hva.2.1.1 hSa (GluingDivisorData.sees_neg hPs)
  obtain ⟨ov, eq⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 hG.1.1 (by intro R hR; exact hSa.1 hR.1) hp
  intro w hw hψ
  have hw' : w ∈ tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) := by rw [htube]; exact ⟨hw, hψ⟩
  obtain ⟨R, hR, hc⟩ := hw'
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  have e : R = R' := eq w.pt R R' hR hR' hc hc' (exists_dominated_nbl_of_psi_le hW hβ G hG ch hch w hR' hc' (by linarith))
  obtain ⟨U, hU, hRU, hUO⟩ := exists_open_nhd_subset_of_over hOa hvst.1 ov hR (by rw [e]; exact hR')
  exact ⟨R, hR.1, hc, U, hU, hRU, hUO⟩

end main

end

end Foliation.AllRanks.Global.JoinOfModels

import Foliation.AllRanks.Global.JoinOfModels.GluingIdealFactorsInvertible

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem closeUp_apply_of_mem {V : Model k K} (hV : IsNormalVariety V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) : extendByClosure V J R = J R := by
  ext f
  constructor
  · rintro ⟨-, hf⟩
    exact hf R hR le_rfl
  · intro hf
    refine ⟨Seeing.isCoherentIdeal_subset hV hJ hR hf, fun R' hR' hle => ?_⟩
    rw [(ChartProperties.idealSheafAxioms k).gen hV hJ hR hR' hle]
    exact Submodule.subset_span hf

theorem nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {X d : IdealSheaf k K}
    (hX : IsFrameSupportedIdeal W β X) (hd : IsFrameSupportedIdeal W β d) (n : IdealSheaf k K) (N C : ℕ) (w : AnalyticFrameLocus W β) (m : ℝ)
    (e1 : negLogIdealNorm W n w.pt - negLogIdealNorm W d w.pt = ((N * C : ℕ) : ℝ) * m) (hm : 3 / 5 ≤ m)
    (e2 : negLogIdealNorm W X w.pt < (C : ℝ) / 5) : negLogIdealNorm W (mulIdeal (powIdeal X N) d) w.pt ≤ negLogIdealNorm W n w.pt := by
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hd, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hX]
  have hC : (0 : ℝ) ≤ ((N * C : ℕ) : ℝ) := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  push_cast at e1 hC
  nlinarith

theorem negLogIdealNorm_le_nsmul_add_negLogIdealNorm_of_eq {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {Y d : IdealSheaf k K}
    (hY : IsFrameSupportedIdeal W β Y) (hd : IsFrameSupportedIdeal W β d) (n : IdealSheaf k K) (N C : ℕ) (w : AnalyticFrameLocus W β) (m : ℝ)
    (e1 : negLogIdealNorm W n w.pt - negLogIdealNorm W d w.pt = ((N * C : ℕ) : ℝ) * m) (hm : m = 0) :
    negLogIdealNorm W n w.pt ≤ negLogIdealNorm W (mulIdeal (powIdeal Y N) d) w.pt := by
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hY _) hd, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hY]
  rw [hm, mul_zero] at e1
  have := negLogIdealNorm_nonneg_of_isFrameSupportedIdeal hW hβ hY w
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

end gen

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_dominated_nbl_of_psi_le {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus W β) {R : Subalgebra k K}
    (hR : R ∈ G.gluedModel ch) (hc : w.pt.HasCenter R) (hψ : G.ψ w ≤ (G.windowStart : ℝ) + 3 / 5) :
    ∃ R' ∈ normalizedBlowup W G.blowupIdealA, Dominates R R' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, -, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hNgl : 0 < ch.gluingExponent := hch.2.2.2.2.2.1
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hv.1 hR)
  obtain ⟨R₁, hR₁, hdy⟩ := hv.2.1.1 R hR
  obtain ⟨a, ha0, ha⟩ := principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR (G.mixedIdealA ch) ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inl rfl))
  refine dominates_blowup_of_gluingIdeal_principal_of_negLogIdealNorm_lt hW hβ hNgl hJa hda hna hb.1 hb.2.1 hR₁ hdy w hc ⟨a, ha0, ha⟩ ?_
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJa _) hda, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJa]
  have e1 := (hval w).1
  have e2 := (hch.2.2.2.2.1 w).1
  have hm : (1 : ℝ) / 5 ≤ max 0 ((G.windowStart : ℝ) + 4 / 5 - G.ψ w) := le_max_of_le_right (by linarith)
  have hC : (0 : ℝ) ≤ ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) := Nat.cast_nonneg _
  have hN : (0 : ℝ) < ch.gluingExponent := by exact_mod_cast hNgl
  push_cast at e1 hC
  nlinarith

theorem exists_dominated_nbl_of_le_psi {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus W β) {R : Subalgebra k K}
    (hR : R ∈ G.gluedModel ch) (hc : w.pt.HasCenter R) (hψ : (G.windowStart : ℝ) + 2 / 5 ≤ G.ψ w) :
    ∃ R' ∈ normalizedBlowup W G.blowupIdealB, Dominates R R' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, -, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hNgl : 0 < ch.gluingExponent := hch.2.2.2.2.2.1
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hv.1 hR)
  obtain ⟨R₁, hR₁, hdy⟩ := hv.2.1.1 R hR
  obtain ⟨a, ha0, ha⟩ := principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR (G.mixedIdealB ch)
    ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inl rfl)))
  refine dominates_blowup_of_gluingIdeal_principal_of_negLogIdealNorm_lt hW hβ hNgl hJb hdb hnb hb.1 hb.2.1 hR₁ hdy w hc ⟨a, ha0, ha⟩ ?_
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJb _) hdb, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJb]
  have e1 := (hval w).2
  have e2 := (hch.2.2.2.2.1 w).2.1
  have hm : (1 : ℝ) / 5 ≤ max 0 (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) := le_max_of_le_right (by linarith)
  have hC : (0 : ℝ) ≤ ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) := Nat.cast_nonneg _
  have hN : (0 : ℝ) < ch.gluingExponent := by exact_mod_cast hNgl
  push_cast at e1 hC
  nlinarith

theorem gluingIdeal_principal_on_lowerPart {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    (tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) = tube W β G.pieceA ∩ {w | G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5}) ∧
    ∀ R ∈ effectiveLocus W G.presOneFifth.neg G.pieceA, IsPrincipalAt (pullback W (G.gluingIdeal ch)) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  obtain ⟨hJa, hJb, hSa, hSb, hLa, hLb, hpairs, hχ, h0, h1, hP, hM, hMid, hcent⟩ := hG
  obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hOW : LiesOver (normalizedBlowup W G.blowupIdealA) W := hva.2.1.1
  have hPp : SeesPresentationStrongly W β G.pieceA G.presOneFifth G.presOneFifthMin ∧ G.presOneFifthMin.N = G.presOneFifth.N := by
    have := hpairs (G.presOneFifth, G.presOneFifthMin) (by simp [ListedPiecesGluingData.presentationPairs])
    exact ⟨this.2.1, this.1⟩
  have hBm : IsFrameBlowupModel W β (normalizedBlowup W G.blowupIdealA) := ⟨G.blowupIdealA, hJa, rfl⟩
  have h0' := strongSeeingNeg k K W β hW hβ _ _ hBm hSa G.presOneFifth G.presOneFifthMin hPp.2 hPp.1
  have ht := (strongSeeingSplits k K W β hW hβ _ _ hBm hSa _ _ h0'.2).2.2
  have htube : tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) = tube W β G.pieceA ∩ {w | G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5} := by
    rw [ht, h0'.1, hP]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  refine ⟨htube, fun R hR => ?_⟩
  have hRS : R ∈ G.pieceA := hR.1
  have hRa : R ∈ normalizedBlowup W G.blowupIdealA := hSa.1 hRS
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hva.1 hRa
  obtain ⟨RW, hRW, hdW⟩ := hOW R hRa
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5 := fun w hc => by
    have hw : w ∈ tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) := ⟨R, hR, hc⟩
    rw [htube] at hw
    exact hw.2
  obtain ⟨pna, pda, pnb, pdb⟩ := hpr R (Or.inl hRS)
  have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa ⟨R, hRS⟩
  have pA : ∀ i, IsPrincipalAt (pullback W (G.closureIdealA ch i)) R := fun i => by
    unfold IsPrincipalAt
    rw [(hA i).2 R hRa]
    obtain ⟨a, ha⟩ := hva.2.2.1 R hRa
    obtain ⟨c, hc⟩ := ((hLa i).2.2.1 R hRS).1
    refine ⟨a ^ ch.closureExponent * c, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow ha ch.closureExponent) ?_⟩
    rw [closeUp_apply_of_mem hSav (hLa i).1 hRS]
    exact hc
  have act : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → IsPrincipalAt (pullback W X) R → (∀ w : AnalyticFrameLocus W β, negLogIdealNorm W X w.pt < (ch.valuationBound : ℝ) / 5) →
      IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch))) R := by
    intro X hX pX hXb
    refine principal_gluingIdeal_of_negLogIdealNorm_le_n hW hβ hva.1 hOW ch.gluingExponent hX hda hna hRa pX pda (fun w hc => ?_)
    refine nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ hX hda _ ch.gluingExponent ch.valuationBound w _ (hval w).1 ?_ (hXb w)
    exact le_max_of_le_right (by linarith [hψ w hc])
  have pas : ∀ Y : IdealSheaf k K, IsFrameSupportedIdeal W β Y →
      IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal Y ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch))) R := by
    intro Y hY
    refine principal_gluingIdeal_of_negLogIdealNorm_n_le hW hβ hva.1 hOW ch.gluingExponent hY hdb hnb hRa pnb (fun w hc => ?_)
    exact negLogIdealNorm_le_nsmul_add_negLogIdealNorm_of_eq hW hβ hY hdb _ ch.gluingExponent ch.valuationBound w _ (hval w).2 (max_eq_left (by linarith [hψ w hc]))
  refine principal_pull_idealListProd hW hRW hRl hdW _ (fun I hI => ?_)
  rcases (mem_factors_gluingIdeal_iff G ch I).1 hI with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact act G.blowupIdealA hJa (hva.2.2.1 R hRa) (fun w => (hbd w).1)
  · exact pas G.blowupIdealB hJb
  · exact pna
  · exact pda
  · exact pnb
  · exact pdb
  · exact act (G.closureIdealA ch i) (hA i).1 (pA i) (fun w => (hbd w).2.2.1 i)
  · exact pas (G.closureIdealB ch i) (hB i).1

theorem gluingIdeal_principal_on_upperPart {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    (tube W β (effectiveLocus W G.presFourFifths G.pieceB) = tube W β G.pieceB ∩ {w | (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w}) ∧
    ∀ R ∈ effectiveLocus W G.presFourFifths G.pieceB, IsPrincipalAt (pullback W (G.gluingIdeal ch)) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  obtain ⟨hJa, hJb, hSa, hSb, hLa, hLb, hpairs, hχ, h0, h1, hP, hM, hMid, hcent⟩ := hG
  obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hOW : LiesOver (normalizedBlowup W G.blowupIdealB) W := hvb.2.1.1
  have hMp : SeesPresentationStrongly W β G.pieceB G.presFourFifths G.presFourFifthsMin := (hpairs (G.presFourFifths, G.presFourFifthsMin) (by simp [ListedPiecesGluingData.presentationPairs])).2.2
  have hBm : IsFrameBlowupModel W β (normalizedBlowup W G.blowupIdealB) := ⟨G.blowupIdealB, hJb, rfl⟩
  have ht := (strongSeeingSplits k K W β hW hβ _ _ hBm hSb _ _ hMp).2.2
  have htube : tube W β (effectiveLocus W G.presFourFifths G.pieceB) = tube W β G.pieceB ∩ {w | (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w} := by
    rw [ht, hM]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  refine ⟨htube, fun R hR => ?_⟩
  have hRS : R ∈ G.pieceB := hR.1
  have hRb : R ∈ normalizedBlowup W G.blowupIdealB := hSb.1 hRS
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvb.1 hRb
  obtain ⟨RW, hRW, hdW⟩ := hOW R hRb
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w := fun w hc => by
    have hw : w ∈ tube W β (effectiveLocus W G.presFourFifths G.pieceB) := ⟨R, hR, hc⟩
    rw [htube] at hw
    exact hw.2
  obtain ⟨pna, pda, pnb, pdb⟩ := hpr R (Or.inr hRS)
  have hSbv : IsNormalVariety G.pieceB := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hSb ⟨R, hRS⟩
  have pB : ∀ i, IsPrincipalAt (pullback W (G.closureIdealB ch i)) R := fun i => by
    unfold IsPrincipalAt
    rw [(hB i).2 R hRb]
    obtain ⟨a, ha⟩ := hvb.2.2.1 R hRb
    obtain ⟨c, hc⟩ := ((hLb i).2.2.1 R hRS).1
    refine ⟨a ^ ch.closureExponent * c, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow ha ch.closureExponent) ?_⟩
    rw [closeUp_apply_of_mem hSbv (hLb i).1 hRS]
    exact hc
  have act : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → IsPrincipalAt (pullback W X) R → (∀ w : AnalyticFrameLocus W β, negLogIdealNorm W X w.pt < (ch.valuationBound : ℝ) / 5) →
      IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch))) R := by
    intro X hX pX hXb
    refine principal_gluingIdeal_of_negLogIdealNorm_le_n hW hβ hvb.1 hOW ch.gluingExponent hX hdb hnb hRb pX pdb (fun w hc => ?_)
    refine nsmul_negLogIdealNorm_add_negLogIdealNorm_le_of_large_gap hW hβ hX hdb _ ch.gluingExponent ch.valuationBound w _ (hval w).2 ?_ (hXb w)
    exact le_max_of_le_right (by linarith [hψ w hc])
  have pas : ∀ Y : IdealSheaf k K, IsFrameSupportedIdeal W β Y →
      IsPrincipalAt (pullback W (addIdeal (mulIdeal (powIdeal Y ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch))) R := by
    intro Y hY
    refine principal_gluingIdeal_of_negLogIdealNorm_n_le hW hβ hvb.1 hOW ch.gluingExponent hY hda hna hRb pna (fun w hc => ?_)
    exact negLogIdealNorm_le_nsmul_add_negLogIdealNorm_of_eq hW hβ hY hda _ ch.gluingExponent ch.valuationBound w _ (hval w).1 (max_eq_left (by linarith [hψ w hc]))
  refine principal_pull_idealListProd hW hRW hRl hdW _ (fun I hI => ?_)
  rcases (mem_factors_gluingIdeal_iff G ch I).1 hI with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact pas G.blowupIdealA hJa
  · exact act G.blowupIdealB hJb (hvb.2.2.1 R hRb) (fun w => (hbd w).2.1)
  · exact pna
  · exact pda
  · exact pnb
  · exact pdb
  · exact pas (G.closureIdealA ch i) (hA i).1
  · exact act (G.closureIdealB ch i) (hB i).1 (pB i) (fun w => (hbd w).2.2.2 i)

end main

end

end Foliation.AllRanks.Global.JoinOfModels

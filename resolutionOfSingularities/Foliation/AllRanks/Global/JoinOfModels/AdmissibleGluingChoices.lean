import Foliation.AllRanks.Global.JoinOfModels.GluingTwoListedPieces
import Foliation.AllRanks.Global.FoliationFreePatching.IdealExtensionToModel
import Foliation.Curves.GlobalStep.GluingIdealsConstruction

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isFrameSupportedIdeal_idealListProd {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) :
    ∀ l : List (IdealSheaf k K), (∀ I ∈ l, IsFrameSupportedIdeal W β I) → IsFrameSupportedIdeal W β (idealListProd l)
  | [], _ => FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
  | a :: l, h => by
    show IsFrameSupportedIdeal W β (mulIdeal a (idealListProd l))
    exact FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (h a (List.mem_cons_self ..))
      (isFrameSupportedIdeal_idealListProd hW hβ l (fun I hI => h I (List.mem_cons_of_mem _ hI)))

theorem fin_le_univ_sup {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ Finset.univ.sup f :=
  Finset.le_sup (f := f) (Finset.mem_univ i)

end

end

theorem admissibleGluingExponentsExist : AdmissibleGluingExponentsExist.{u} := by
  intro k K _ _ _ _ W β hW hβ G hG
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hJa, hJb, hSa, hSb, hLa, hLb, hpairs, hχ, h0, h1, hP, hM, hMid, hcent⟩ := hG
  have hMp : SeesPresentationStrongly W β G.pieceA G.presFourFifths G.presFourFifthsMin ∧ SeesPresentationStrongly W β G.pieceB G.presFourFifths G.presFourFifthsMin ∧ G.presFourFifthsMin.N = G.presFourFifths.N := by
    have := hpairs (G.presFourFifths, G.presFourFifthsMin) (by simp [ListedPiecesGluingData.presentationPairs])
    exact ⟨this.2.1, this.2.2, this.1⟩
  have hPp : SeesPresentationStrongly W β G.pieceA G.presOneFifth G.presOneFifthMin ∧ SeesPresentationStrongly W β G.pieceB G.presOneFifth G.presOneFifthMin ∧ G.presOneFifthMin.N = G.presOneFifth.N := by
    have := hpairs (G.presOneFifth, G.presOneFifthMin) (by simp [ListedPiecesGluingData.presentationPairs])
    exact ⟨this.2.1, this.2.2, this.1⟩
  have hMB := hMp.1.1.1
  have hMmB := hMp.1.2.1.1
  have hPB := hPp.1.1.1
  have hPmB := hPp.1.2.1.1
  refine ⟨?_, fun ch hch => ?_⟩
  ·
    have ea := fun i : Fin G.listA.length =>
      extendsIdealToModel k K W β hW hβ G.blowupIdealA hJa G.pieceA hSa (G.listA.ideal i) (hLa i).1 (hLa i).2.1
    have eb := fun i : Fin G.listB.length =>
      extendsIdealToModel k K W β hW hβ G.blowupIdealB hJb G.pieceB hSb (G.listB.ideal i) (hLb i).1 (hLb i).2.1
    choose da hda using ea
    choose db hdb using eb
    have hdA : ∀ i, da i ≤ 1 + Finset.univ.sup da + Finset.univ.sup db := fun i => by
      have := fin_le_univ_sup da i; omega
    have hdB : ∀ i, db i ≤ 1 + Finset.univ.sup da + Finset.univ.sup db := fun i => by
      have := fin_le_univ_sup db i; omega
    set dd : ℕ := 1 + Finset.univ.sup da + Finset.univ.sup db with hdd
    have hAB : ∀ i, IsFrameSupportedIdeal W β (closurePowMulIdeal W G.blowupIdealA G.pieceA dd (G.listA.ideal i)) := fun i => (hda i dd (hdA i)).1
    have hBB : ∀ i, IsFrameSupportedIdeal W β (closurePowMulIdeal W G.blowupIdealB G.pieceB dd (G.listB.ideal i)) := fun i => (hdb i dd (hdB i)).1
    obtain ⟨NA, hNA⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ hJa
    obtain ⟨NB, hNB⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ hJb
    choose na hna using fun i => FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ (hAB i)
    choose nb hnb using fun i => FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ (hBB i)
    set T : ℕ := NA + NB + Finset.univ.sup na + Finset.univ.sup nb + 1 with hT
    have hMN : 0 < G.presFourFifths.N := hMB.2.2
    have hPN : 0 < G.presOneFifth.N := hPB.2.2
    refine ⟨⟨dd, 5 * T, G.presFourFifths.N * G.presOneFifth.N⟩, by dsimp only; omega, fun i => ⟨hAB i, (hda i dd (hdA i)).2.1⟩,
      fun i => ⟨hBB i, (hdb i dd (hdB i)).2.1⟩, by dsimp only; omega, fun w => ⟨?_, ?_, fun i => ?_, fun i => ?_⟩,
      Nat.mul_pos hMN hPN, ⟨G.presOneFifth.N * (5 * T), by ring⟩, ⟨G.presFourFifths.N * (5 * T), by ring⟩⟩
    · have h := (hNA w).2
      show negLogIdealNormOnLocus W β W G.blowupIdealA w < _
      have : (NA : ℝ) + 1 ≤ (T : ℝ) := by rw [hT]; push_cast; have := (Nat.cast_nonneg (α := ℝ) NB);
                                             have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup na));
                                             have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup nb)); linarith
      push_cast; linarith
    · have h := (hNB w).2
      show negLogIdealNormOnLocus W β W G.blowupIdealB w < _
      have : (NB : ℝ) + 1 ≤ (T : ℝ) := by rw [hT]; push_cast; have := (Nat.cast_nonneg (α := ℝ) NA);
                                             have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup na));
                                             have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup nb)); linarith
      push_cast; linarith
    · have h := (hna i w).2
      show negLogIdealNormOnLocus W β W (closurePowMulIdeal W G.blowupIdealA G.pieceA dd (G.listA.ideal i)) w < _
      have hle : (na i : ℝ) ≤ (Finset.univ.sup na : ℕ) := by exact_mod_cast fin_le_univ_sup na i
      have : ((Finset.univ.sup na : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by
        rw [hT]; push_cast; have := (Nat.cast_nonneg (α := ℝ) NA); have := (Nat.cast_nonneg (α := ℝ) NB);
        have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup nb)); linarith
      push_cast; linarith
    · have h := (hnb i w).2
      show negLogIdealNormOnLocus W β W (closurePowMulIdeal W G.blowupIdealB G.pieceB dd (G.listB.ideal i)) w < _
      have hle : (nb i : ℝ) ≤ (Finset.univ.sup nb : ℕ) := by exact_mod_cast fin_le_univ_sup nb i
      have : ((Finset.univ.sup nb : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by
        rw [hT]; push_cast; have := (Nat.cast_nonneg (α := ℝ) NA); have := (Nat.cast_nonneg (α := ℝ) NB);
        have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.sup na)); linarith
      push_cast; linarith
  · obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
    have hna : IsFrameSupportedIdeal W β (G.numeratorA ch) := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hMmB.2.1 _
    have hda : IsFrameSupportedIdeal W β (G.denominatorA ch) := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hMmB.1 _
    have hnb : IsFrameSupportedIdeal W β (G.numeratorB ch) := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hPB.1 hPmB.2.1) _
    have hdb : IsFrameSupportedIdeal W β (G.denominatorB ch) := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hPB.2.1 hPmB.1) _
    have hIa : IsFrameSupportedIdeal W β (G.mixedIdealA ch) := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJa _) hda) hna
    have hIb : IsFrameSupportedIdeal W β (G.mixedIdealB ch) := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJb _) hdb) hnb
    have hIDa : ∀ i, IsFrameSupportedIdeal W β (G.mixedMemberIdealA ch i) := fun i =>
      FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (hA i).1 _) hda) hna
    have hIDb : ∀ i, IsFrameSupportedIdeal W β (G.mixedMemberIdealB ch i) := fun i =>
      FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (hB i).1 _) hdb) hnb
    refine ⟨hna, hda, hnb, hdb, ?_, ?_, fun w => ⟨?_, ?_⟩⟩
    · apply isFrameSupportedIdeal_idealListProd hW hβ
      intro I hI
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hI
      rcases hI with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact hIa
      · exact hIb
      · exact hna
      · exact hda
      · exact hnb
      · exact hdb
      · exact hIDa i
      · exact hIDb i
    · have hp : ∀ (J : IdealSheaf k K) (V : Model k K), IsFrameSupportedIdeal W β J → IsOpenSubspace V (normalizedBlowup W J) →
          SeesPresentationStrongly W β V G.presFourFifths G.presFourFifthsMin → SeesPresentationStrongly W β V G.presOneFifth G.presOneFifthMin → ∀ R ∈ V,
          IsPrincipalAt (pullback W (G.numeratorA ch)) R ∧ IsPrincipalAt (pullback W (G.denominatorA ch)) R ∧ IsPrincipalAt (pullback W (G.numeratorB ch)) R ∧
            IsPrincipalAt (pullback W (G.denominatorB ch)) R := by
        intro J V hJ hV sM sP R hR
        have hJ' : IsFrameBlowupModel W β (normalizedBlowup W J) := ⟨J, hJ, rfl⟩
        have aM := sM.2.1.2 R hR
        have aP := sP.1.2 R hR
        have bP := sP.2.1.2 R hR
        exact ⟨principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR aM.2 _, principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR aM.1 _,
          principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR (principal_pull_mulIdeal hW hJ' hV hR aP.1 bP.2) _,
          principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR (principal_pull_mulIdeal hW hJ' hV hR aP.2 bP.1) _⟩
      rintro R (hR | hR)
      · exact hp G.blowupIdealA G.pieceA hJa hSa hMp.1 hPp.1 R hR
      · exact hp G.blowupIdealB G.pieceB hJb hSb hMp.2.1 hPp.2.1 R hR
    ·
      have he : ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) = (G.lowerExponent ch : ℝ) * G.presFourFifths.N := by
        show ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) = ((ch.gluingExponent * ch.valuationBound / G.presFourFifths.N : ℕ) : ℝ) * G.presFourFifths.N
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdM]
      have hNpos : (0 : ℝ) < G.presFourFifths.N := by exact_mod_cast hMB.2.2
      have hfn := congrFun hMp.1.2.2 w
      rw [hM] at hfn
      simp only [IdealQuotientPresentation.toFun] at hfn
      rw [hMp.2.2] at hfn
      show negLogIdealNorm W (powIdeal G.presFourFifthsMin.J₂ (G.lowerExponent ch)) w.pt - negLogIdealNorm W (powIdeal G.presFourFifthsMin.J₁ (G.lowerExponent ch)) w.pt = _
      rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hMmB.2.1, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hMmB.1, he]
      have key : negLogIdealNorm W G.presFourFifthsMin.J₁ w.pt - negLogIdealNorm W G.presFourFifthsMin.J₂ w.pt =
          G.presFourFifths.N * min (G.ψ w - ((G.windowStart : ℝ) + 4 / 5)) 0 := by
        rw [← hfn]; field_simp
      have : max 0 ((G.windowStart : ℝ) + 4 / 5 - G.ψ w) = - min (G.ψ w - ((G.windowStart : ℝ) + 4 / 5)) 0 := by
        rcases le_total (G.ψ w - ((G.windowStart : ℝ) + 4 / 5)) 0 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      rw [this]
      linear_combination (-(G.lowerExponent ch : ℝ)) * key
    ·
      have he : ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) = (G.upperExponent ch : ℝ) * G.presOneFifth.N := by
        show ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) = ((ch.gluingExponent * ch.valuationBound / G.presOneFifth.N : ℕ) : ℝ) * G.presOneFifth.N
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdP]
      have hNpos : (0 : ℝ) < G.presOneFifth.N := by exact_mod_cast hPB.2.2
      have hfn := congrFun hPp.1.2.2 w
      have hfn0 := congrFun hP w
      rw [hP] at hfn
      simp only [IdealQuotientPresentation.toFun] at hfn hfn0
      rw [hPp.2.2] at hfn
      show negLogIdealNorm W (powIdeal (mulIdeal G.presOneFifth.J₁ G.presOneFifthMin.J₂) (G.upperExponent ch)) w.pt -
        negLogIdealNorm W (powIdeal (mulIdeal G.presOneFifth.J₂ G.presOneFifthMin.J₁) (G.upperExponent ch)) w.pt = _
      rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hPB.1 hPmB.2.1), FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hPB.2.1 hPmB.1),
        FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hPB.1 hPmB.2.1, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hPB.2.1 hPmB.1, he]
      have k1 : negLogIdealNorm W G.presOneFifth.J₁ w.pt - negLogIdealNorm W G.presOneFifth.J₂ w.pt = G.presOneFifth.N * (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) := by
        rw [← hfn0]; field_simp
      have k2 : negLogIdealNorm W G.presOneFifthMin.J₁ w.pt - negLogIdealNorm W G.presOneFifthMin.J₂ w.pt =
          G.presOneFifth.N * min (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) 0 := by
        rw [← hfn]; field_simp
      have : max 0 (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) =
          (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) - min (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) 0 := by
        rcases le_total (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) 0 with h | h
        · rw [max_eq_left h, min_eq_left h]; ring
        · rw [max_eq_right h, min_eq_right h]; ring
      rw [this]
      linear_combination (G.upperExponent ch : ℝ) * k1 - (G.upperExponent ch : ℝ) * k2

end Foliation.AllRanks.Global.JoinOfModels

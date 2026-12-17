import Foliation.AllRanks.Local.TerminalCase.ChartRowSetup

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists Foliation.Statement TowerCharts
open TerminalCase
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ}

theorem norm_xpow_mul_ev_lt_one (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) {N : ℝ} (hN : 0 < N)
    (hNG : N ∈ divisibleValueGroup S.residueField) {g : E} (hg : g ∈ CS.finalChart) : ‖S.frame.valuePow N * S.residueEval g‖ < 1 := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 (Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup)
  have hn := CodimOne.CurvesInputs.norm_ev_le_one_of_mem_R hSr hP.b2L2 hP.b2D5 hc hM hg
  rw [norm_mul, Curves.Local.BoundedCase.norm_xpow_eq_exp hSr.frame_standard.2 hNG]
  have h1 : Real.exp (-N) < 1 := (Real.exp_lt_exp.2 (by linarith : -N < 0)).trans_eq Real.exp_zero
  calc Real.exp (-N) * ‖S.residueEval g‖ ≤ Real.exp (-N) * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact h1

theorem frameDeriv_boundaryParam_row (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (i : Fin S.frame.valueRank) :
    ∃ g ∈ CS.finalChart, TS.frameDeriv j (S.chartMonomialCoord CS.chart i) = g * S.chartMonomialCoord CS.chart i ∧
      residueInKappa S.frame (S.residueEval g) = residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame j (CS.chart.exponent i)) := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hF : S.frame.IsMonomialFrame := hSr.frame_standard.2
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 (Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup)
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hSr.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hSr.frame_standard.1.2.2 hSr.frame_standard.2 ha
  have hRO : ∀ {x : E}, x ∈ CS.finalChart → x ∈ S.strictHenselization := fun hx =>
    CodimOne.CurvesInputs.R_le_Osh hSr hP.b2L2 hP.b2D5 hc hM hx
  obtain ⟨V0, hV0, hdE, hup, -, -, helR, -, hN, hNG, hNR⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS j
  have hXN : S.liftedMonomial CS.errorExponent ∈ CS.finalChart := CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing hP.b2L1 hSr hP.c1L7 hc _ hNR
  have hgG : CS.chart.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem i
  have hxK : S.frame.valuePow (CS.chart.exponent i) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hgG
  have hxne : S.frame.valuePow (CS.chart.exponent i) ≠ 0 := hF.valuePow_ne_zero _ hgG
  have helRi : TS.frame.logDerivOfMonomial S.frame j (CS.chart.exponent i) ∈ CS.chart.stageRing S.extendedTower.numBlocks := helR _ (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have helK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc helRi
  have hd : TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (CS.chart.exponent i)) = TS.frame.logDerivOfMonomial S.frame j (CS.chart.exponent i) * S.frame.valuePow (CS.chart.exponent i) := by
    unfold TerminalFrame.logDerivOfMonomial; rw [div_mul_cancel₀ _ hxne]
  obtain ⟨g0, hg0, hg0e⟩ := hV0.2 (S.chartMonomialCoord CS.chart i) (Or.inl ⟨i, rfl⟩)
  have hupel : S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (CS.chart.exponent i)) ∈ CS.finalChart :=
    CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ helRi
  refine ⟨S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (CS.chart.exponent i)) + S.liftedMonomial CS.errorExponent * g0, add_mem hupel (mul_mem hXN hg0), ?_, ?_⟩
  · have hx : S.chartMonomialCoord CS.chart i = S.residueEvalInv (S.frame.valuePow (CS.chart.exponent i)) := rfl
    rw [hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, hg0e, hx, (hup _ hxK).2, hd,
      up_mul_of_toIsStandardRings hSr hP.b2L1 helK.1 hxK]
    ring
  · rw [hSr.residueEval_add _ (hRO hupel) _ (hRO (mul_mem hXN hg0)), hSr.residueEval_mul _ (hRO hXN) _ (hRO hg0),
      (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 helK.1).2, (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hP.b2L1 hNG).2]
    refine residueInKappa_eq_of_norm_sub_lt_one hk1 hk2 helK.2 ?_
    rw [add_sub_cancel_left]
    exact norm_xpow_mul_ev_lt_one hTS hCS hN hNG hg0

theorem frameDeriv_omega_row_of_lt (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (i : Fin S.numRoots)
    (L : Fin S.dim) (hL : (L : ℕ) = i) :
    ∃ g ∈ CS.finalChart, TS.frameDeriv j (S.scaledParam (TS.chartExponents CS.completionExponent) L) = g * S.scaledParam (TS.chartExponents CS.completionExponent) L ∧
      residueInKappa S.frame (S.residueEval g) =
        residueInKappa S.frame (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i - TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent)) := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 (Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup)
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hSr.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hSr.frame_standard.1.2.2 hSr.frame_standard.2 ha
  have hRO : ∀ {x : E}, x ∈ CS.finalChart → x ∈ S.strictHenselization := fun hx =>
    CodimOne.CurvesInputs.R_le_Osh hSr hP.b2L2 hP.b2D5 hc hM hx
  obtain ⟨V0, hV0, hdE, -, hom, -, helR, -, hN, hNG, hNR⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS j
  have hXN : S.liftedMonomial CS.errorExponent ∈ CS.finalChart := CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing hP.b2L1 hSr hP.c1L7 hc _ hNR
  have hab : TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i ∈ CS.chart.stageRing S.extendedTower.numBlocks := (hCS.frameCoeff_integral j).2.2.1 i
  have h2M : 2 * CS.completionExponent ∈ CS.chart.lattice := by
    have := hCS.exponents_mem_lattice.2.2.2.2.1; rw [two_mul]; exact add_mem this this
  have hel : TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent) ∈ CS.chart.stageRing S.extendedTower.numBlocks := helR _ h2M
  have habK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hab
  have helK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hel
  have hu1 : S.residueEvalInv (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) ∈ CS.finalChart := CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ hab
  have hu2 : S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent)) ∈ CS.finalChart := CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ hel
  obtain ⟨g0, hg0, hg0e⟩ := hV0.2 (S.scaledParam (TS.chartExponents CS.completionExponent) L) (Or.inr ⟨L, by omega, rfl⟩)
  refine ⟨(S.residueEvalInv (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) - S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent))) + S.liftedMonomial CS.errorExponent * g0,
    add_mem (sub_mem hu1 hu2) (mul_mem hXN hg0), ?_, ?_⟩
  · rw [hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, hg0e, hom i L hL]
    ring
  · rw [hSr.residueEval_add _ (hRO (sub_mem hu1 hu2)) _ (hRO (mul_mem hXN hg0)), hSr.residueEval_mul _ (hRO hXN) _ (hRO hg0),
      ExpansionFormula.eval_sub hSr (hRO hu1) (hRO hu2),
      (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 habK.1).2, (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 helK.1).2,
      (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hP.b2L1 hNG).2]
    have hn : ‖TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i - TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le habK.2 (by rw [norm_neg]; exact helK.2))
    refine residueInKappa_eq_of_norm_sub_lt_one hk1 hk2 hn ?_
    rw [add_sub_cancel_left]
    exact norm_xpow_mul_ev_lt_one hTS hCS hN hNG hg0

theorem frameDeriv_omega_row_of_le (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (a : Fin (S.dim - S.numRoots))
    (L : Fin S.dim) (hL : (L : ℕ) = S.numRoots + a) :
    ∃ v : ChartParamIndex S → E, (∀ q, v q ∈ CS.finalChart) ∧
      TS.frameDeriv j (S.scaledParam (TS.chartExponents CS.completionExponent) L) = ∑ q, v q * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q ∧
      (∀ p : S.extendedTower.Index, v (.inr (.inl p)) = 0) ∧
      ∀ (b : Fin (S.dim - S.numRoots)) (l' : Fin S.dim), (l' : ℕ) = S.numRoots + b →
        residueInKappa S.frame (S.residueEval (v (.inr (.inr l')))) =
          residueInKappa S.frame (TS.adaptedConnMatrix₂ j a b) - if a = b then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame j CS.completionExponent) else 0 := by
  classical
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hF : S.frame.IsMonomialFrame := hSr.frame_standard.2
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 hMG
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hSr.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hSr.frame_standard.1.2.2 hSr.frame_standard.2 ha
  have hRO : ∀ {x : E}, x ∈ CS.finalChart → x ∈ S.strictHenselization := fun hx =>
    CodimOne.CurvesInputs.R_le_Osh hSr hP.b2L2 hP.b2D5 hc hM hx
  obtain ⟨V0, hV0, hdE, -, -, hom, helR, hXB, hN, hNG, hNR⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS j
  have hωR : ∀ l, S.scaledParam (TS.chartExponents CS.completionExponent) l ∈ CS.finalChart := fun l => CodimOne.CurvesInputs.omega_mem_R' CS.chart _ l
  have hXI : InBoundaryIdeal S CS.chart (TS.chartExponents CS.completionExponent) (V0 (S.scaledParam (TS.chartExponents CS.completionExponent) L) * S.liftedMonomial CS.errorExponent) := by
    have h := inBoundaryIdeal_up_xpow_mul hSr hP hc (TS.chartExponents CS.completionExponent) hNG hN.ne' hNR (CS.chart.stageRing S.extendedTower.numBlocks).one_mem
    rw [mul_one] at h
    exact inBoundaryIdeal_mul (hV0.1 _ (hωR L)) h
  obtain ⟨bx, hbx, hbxe⟩ := hXI
  have hLr : S.numRoots ≤ (L : ℕ) := by omega
  have helL : TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L) ∈ CS.chart.stageRing S.extendedTower.numBlocks := helR _ (hM L).2
  have hupL : S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L)) ∈ CS.finalChart :=
    CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ helL
  set XB : Fin S.dim → E := fun l' => S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent L) * CS.connCoeff j L l' with hXBdef
  have hXBR : ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → XB l' ∈ CS.finalChart := fun l' hl' => by
    have h2 : (l' : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l'.isLt; omega
    exact (hXB a ⟨(l' : ℕ) - S.numRoots, h2⟩ L l' hL (by simp only; omega)).1
  set bw : Fin S.dim → E := fun l' => (if S.numRoots ≤ (l' : ℕ) then XB l' else 0) -
    (if l' = L then S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L)) else 0) with hbw
  have hbwR : ∀ l', bw l' ∈ CS.finalChart := fun l' => by
    refine sub_mem ?_ ?_
    · split_ifs with h; exacts [hXBR l' h, zero_mem _]
    · split_ifs; exacts [hupL, zero_mem _]
  refine ⟨Sum.elim bx (Sum.elim (fun _ => 0) bw), fun q => ?_, ?_, fun p => rfl, fun b l' hl' => ?_⟩
  · rcases q with i | p | l
    · exact hbx i
    · exact zero_mem _
    · exact hbwR l
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    have e1 : ∑ l : Fin S.dim, bw l * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inr l)) =
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
          S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent L) * CS.connCoeff j L l' * S.scaledParam (TS.chartExponents CS.completionExponent) l' else 0) -
        S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L)) * S.scaledParam (TS.chartExponents CS.completionExponent) L := by
      have e2 : ∀ l : Fin S.dim, bw l * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inr l)) =
          (if S.numRoots ≤ (l : ℕ) then
            S.liftedMonomial (TS.chartExponents CS.completionExponent l - TS.chartExponents CS.completionExponent L) * CS.connCoeff j L l * S.scaledParam (TS.chartExponents CS.completionExponent) l else 0) -
          (if l = L then S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L)) * S.scaledParam (TS.chartExponents CS.completionExponent) L else 0) := by
        intro l
        show bw l * S.scaledParam (TS.chartExponents CS.completionExponent) l = _
        simp only [hbw, hXBdef, sub_mul, ite_mul, zero_mul]
        congr 1
        split_ifs with h
        · rw [h]
        · rfl
      simp only [e2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e1, hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, hom L hLr, mul_comm (S.liftedMonomial CS.errorExponent),
      hbxe]
    have e3 : ∑ i, bx i * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inl i) = ∑ i, bx i * S.chartMonomialCoord CS.chart i := rfl
    rw [e3]; ring
  ·
    have hl'r : S.numRoots ≤ (l' : ℕ) := by omega
    obtain ⟨-, hev⟩ := hXB a b L l' hL hl'
    change residueInKappa S.frame (S.residueEval (bw l')) = _
    have hH : TS.adaptedConnMatrix₂ j a b ∈ CS.chart.stageRing S.extendedTower.numBlocks := (hCS.frameCoeff_integral j).2.2.2 a b
    have hHK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hH
    have hM'L : CS.completionExponent ∈ CS.chart.lattice := hCS.exponents_mem_lattice.2.2.2.2.1
    have helM' := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc (helR _ hM'L)
    have helLK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc helL
    by_cases hab : a = b
    · subst hab
      have hlL : l' = L := Fin.ext (by omega)
      subst hlL
      have hbwe : bw l' = XB l' - S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent l')) := by
        rw [hbw]; dsimp only; rw [if_pos hl'r, if_pos rfl]
      rw [hbwe, ExpansionFormula.eval_sub hSr (hRO (hXBR l' hl'r)) (hRO hupL), hev,
        (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 helLK.1).2, if_pos rfl, if_pos rfl]
      have hMl : TS.chartExponents CS.completionExponent l' = CS.completionExponent - TS.adaptedExponent₂ a := by
        unfold TerminalSettingData.chartExponents; rw [dif_neg (by omega)]
        congr 2; exact Fin.ext (by simp only; omega)
      have hadd : TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₂ a) + TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent l') = TS.frame.logDerivOfMonomial S.frame j CS.completionExponent := by
        rw [hMl]
        have h := logDeriv_xpow_add hF (TS.frame.scaledFrameAnchor S.frame j) (hTS.adaptedExponent₂_mem_divisibleValueGroup a)
          (sub_mem (RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hM'L) (hTS.adaptedExponent₂_mem_divisibleValueGroup a))
        unfold TerminalFrame.logDerivOfMonomial
        rw [← h]; congr 2 <;> ring
      have e : TS.adaptedConnMatrix₂ j a a - TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₂ a) - TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent l') =
          TS.adaptedConnMatrix₂ j a a - TS.frame.logDerivOfMonomial S.frame j CS.completionExponent := by rw [← hadd]; ring
      rw [e, residueInKappa_sub hk1 hk2 hHK.2 helM'.2]
    · have hlL : l' ≠ L := fun h => hab (Fin.ext (by rw [h] at hl'; omega))
      have hbwe : bw l' = XB l' := by
        rw [hbw]; dsimp only; rw [if_pos hl'r, if_neg hlL, sub_zero]
      rw [hbwe, hev, if_neg hab, if_neg hab, sub_zero, sub_zero]

theorem exists_lift_t (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (q : Fin S.frame.residueTrdeg) :
    ∃ f ∈ CS.finalChart, ∀ j, residueInKappa S.frame (S.residueEval (TS.frameDeriv j f)) = residueInKappa S.frame (TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q) := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 (Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup)
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hSr.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hSr.frame_standard.1.2.2 hSr.frame_standard.2 ha
  have hRO : ∀ {x : E}, x ∈ CS.finalChart → x ∈ S.strictHenselization := fun hx =>
    CodimOne.CurvesInputs.R_le_Osh hSr hP.b2L2 hP.b2D5 hc hM hx
  obtain ⟨Sf, hSf⟩ := hc.isBaseChart.residueField_fg
  have htk : S.frame.residueCoord q ∈ CS.chart.residueField := by
    rw [hSf]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨q, rfl⟩)
  have ht0 : S.frame.residueCoord q ∈ CS.chart.stageRing 0 := Curves.Local.Derivations.subset_henselizationIn' _ (Or.inl htk)
  have htJ : S.frame.residueCoord q ∈ CS.chart.stageRing S.extendedTower.numBlocks := TowerChart.R_monotone CS.chart (Nat.zero_le _) ht0
  have htK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc htJ
  have huR : S.residueEvalInv (S.frame.residueCoord q) ∈ CS.finalChart := CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ htJ
  refine ⟨S.residueEvalInv (S.frame.residueCoord q), huR, fun j => ?_⟩
  obtain ⟨V0, hV0, hdE, hup, -, -, -, -, hN, hNG, hNR⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS j
  have hXN : S.liftedMonomial CS.errorExponent ∈ CS.finalChart := CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing hP.b2L1 hSr hP.c1L7 hc _ hNR
  have hbq : TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q ∈ CS.chart.stageRing S.extendedTower.numBlocks := (hCS.frameCoeff_integral j).2.1 q
  have hbqK := chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hbq
  have hbe : TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q = TS.frame.scaledFrameAnchor S.frame j (S.frame.residueCoord q) := rfl
  have hV : V0 (S.residueEvalInv (S.frame.residueCoord q)) ∈ CS.finalChart := hV0.1 _ huR
  obtain ⟨hdK, hdh⟩ := hup _ htK.1
  have hu2 : S.residueEvalInv (TS.frame.scaledFrameAnchor S.frame j (S.frame.residueCoord q)) ∈ CS.finalChart := by
    rw [← hbe]; exact CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ hbq
  rw [hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, hdh,
    hSr.residueEval_add _ (hRO hu2) _ (hRO (mul_mem hXN hV)), hSr.residueEval_mul _ (hRO hXN) _ (hRO hV),
    (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 hdK).2, (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hP.b2L1 hNG).2, ← hbe]
  refine residueInKappa_eq_of_norm_sub_lt_one hk1 hk2 hbqK.2 ?_
  rw [add_sub_cancel_left]
  exact norm_xpow_mul_ev_lt_one hTS hCS hN hNG hV

end Foliation.AllRanks.Local.TerminalCase

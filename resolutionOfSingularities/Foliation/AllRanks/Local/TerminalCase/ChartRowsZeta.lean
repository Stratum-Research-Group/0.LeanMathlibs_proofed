import Foliation.AllRanks.Local.TerminalCase.ChartRowsBoundary

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists Foliation.Statement TowerCharts
open TerminalCase
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Cast
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem chart_cast_u {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) (p : T2.Index) :
    (h ▸ c : TowerChart F T2).normalizedCoord p = c.normalizedCoord (cast (congrArg BlockTower.Index h.symm) p) := by
  subst h; rfl

theorem chart_cast_R' {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) (j : ℕ) : (h ▸ c : TowerChart F T2).stageRing j = c.stageRing j := by
  subst h; rfl

theorem chart_cast_Lat {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) : (h ▸ c : TowerChart F T2).lattice = c.lattice := by
  subst h; rfl

end Cast

theorem ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, ih]

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ}

theorem setting_up_sum (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ExpansionFormula.lift_zero hS hL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ExpansionFormula.lift_add hS hL1 (hf a (Finset.mem_insert_self a s))
        ((algClosureInCompletion S.residueField).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem NStar_sgm_pos (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart)
    (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) (hY : CS.ThickDataCond (chartOfTowerSnoc hT CS.chart).restrict) (j : Fin TS.ρ) :
    0 < CS.thickErrorExponent (CS.thickShift hT j) := by
  obtain ⟨Ry, -, -, -, hrho, -, hRy, -⟩ := hY
  have hthick : TS.tower.IsThick S.frame := hTS.terminalTower_spec.2.1.2.1
  have heta : TS.baseChart.totalGap < ((min TS.η₀ 1 : ℝ) : EReal) := hTS.baseChart_spec.2.1

  have hlt : ∀ p : TS.tower.Index, ((Ry.radius p : ℝ) : EReal) < TS.tower.breadthAt S.frame p := by
    intro p
    obtain ⟨ha, -, hr⟩ := hRy.isBlockData p.1 p.2
    refine lt_of_lt_of_le hr ?_
    unfold BlockTower.breadthAt breadth
    exact le_iSup_of_le (⟨Ry.center p, ha⟩ : TS.tower.stageField S.frame p.1) le_rfl
  have hb : ∀ p : TS.tower.Index, TS.tower.breadthAt S.frame p = (((TS.tower.breadthAt S.frame p).toReal : ℝ) : EReal) := by
    intro p
    refine (EReal.coe_toReal (hthick p) ?_).symm
    exact ne_bot_of_gt (hlt p)
  have hlt' : ∀ p : TS.tower.Index, Ry.radius p < (TS.tower.breadthAt S.frame p).toReal := by
    intro p
    have := hlt p
    rw [hb p] at this
    exact EReal.coe_lt_coe_iff.1 this
  have heta' : (∑ p : TS.tower.Index, ((TS.tower.breadthAt S.frame p).toReal - TS.baseChart.radius p)) < 1 := by
    have e : TS.baseChart.totalGap = (((∑ p : TS.tower.Index, ((TS.tower.breadthAt S.frame p).toReal - TS.baseChart.radius p)) : ℝ) : EReal) := by
      unfold TowerChart.totalGap
      rw [ereal_sum_coe]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [EReal.coe_sub, ← hb p]
    have h1 := heta
    rw [e] at h1
    have h2 : (∑ p : TS.tower.Index, ((TS.tower.breadthAt S.frame p).toReal - TS.baseChart.radius p)) < min TS.η₀ 1 := EReal.coe_lt_coe_iff.1 h1
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  have hσ : CS.thickShift hT j < 1 := by
    have e : CS.thickShift hT j = ∑ p : TS.tower.Index, (Ry.radius p - TS.baseChart.radius p) := by
      unfold TerminalChartData.thickShift DenseBlockData.thickExponentDefect
      refine Finset.sum_congr rfl fun p _ => ?_
      have h := (hrho p).2
      change (chartOfTowerSnoc hT CS.chart).restrict.radius p - (TS.baseChart.radius p - TS.towerShift p) = _
      linarith
    rw [e]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun p _ => by linarith [hlt' p]) heta'
  unfold TerminalChartData.thickErrorExponent
  linarith [hCS.denseExponent_large]

noncomputable def zetaIndex (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) (t : Fin S.denseBlockLength) : S.extendedTower.Index :=
  cast (congrArg BlockTower.Index hT.symm) ((rescaledTower S.frame TS.tower TS.towerShift).lastIdx S.denseBlock t)

theorem zetaIndex_injective (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) : Function.Injective (zetaIndex hT) := by
  intro a b h
  unfold zetaIndex at h
  have h2 : (rescaledTower S.frame TS.tower TS.towerShift).lastIdx S.denseBlock a = (rescaledTower S.frame TS.tower TS.towerShift).lastIdx S.denseBlock b := by
    have := congrArg (cast (congrArg BlockTower.Index hT)) h
    simpa using this
  exact BlockTower.lastIdx_injective _ _ h2

theorem frameDeriv_zeta_row (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart)
    (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) (hZ : CS.DenseBlockCond hT) (hY : CS.ThickDataCond (chartOfTowerSnoc hT CS.chart).restrict)
    (j : Fin TS.ρ) (t : Fin S.denseBlockLength) :
    ∃ v : ChartParamIndex S → E, (∀ q, v q ∈ CS.finalChart) ∧
      TS.frameDeriv j (chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inl (zetaIndex hT t)))) = ∑ q, v q * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q ∧
      (∀ l, v (.inr (.inr l)) = 0) ∧ (∀ p, p ∉ Set.range (zetaIndex hT) → v (.inr (.inl p)) = 0) ∧
      ∀ t', residueInKappa S.frame (S.residueEval (v (.inr (.inl (zetaIndex hT t'))))) =
        residueInKappa S.frame (TS.adaptedConnMatrix₁ j t t') - if t = t' then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame j CS.denseExponent) else 0 := by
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
  have hupR : ∀ {a : Ω}, a ∈ CS.chart.stageRing S.extendedTower.numBlocks → S.residueEvalInv a ∈ CS.finalChart := fun ha =>
    CodimOne.CurvesInputs.up_mem_R hP.b2L1 hSr hP.c1L7 hc _ ha
  obtain ⟨V0, hV0, hdE, hup, -, -, helR, -, hN, hNG, hNR⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS j
  obtain ⟨hAdm, hInX, hHvH, hHvR, -, hG⟩ := zBlockDerivFormula S Ξ TS hTS CS hCS hT j
  have hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a :=
    (terminalDerivationOnAlgClosure S Ξ TS hTS j).1
  have hRc : ∀ n, (chartOfTowerSnoc hT CS.chart).stageRing n = CS.chart.stageRing n := fun n => chart_cast_R' hT CS.chart n
  have hJ : ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).numBlocks = S.extendedTower.numBlocks := by rw [hT]
  have hRJ : ∀ {a : Ω}, a ∈ (chartOfTowerSnoc hT CS.chart).stageRing ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).numBlocks → a ∈ CS.chart.stageRing S.extendedTower.numBlocks := by
    intro a ha; rw [hRc, hJ] at ha; exact ha
  have hcu : ∀ t', CS.chart.normalizedCoord (zetaIndex hT t') = (TS.denseBlockData j).denseCoordinate CS.denseCentres t' := by
    intro t'
    have h1 : (chartOfTowerSnoc hT CS.chart).normalizedCoord ((rescaledTower S.frame TS.tower TS.towerShift).lastIdx S.denseBlock t') = CS.chart.normalizedCoord (zetaIndex hT t') := chart_cast_u hT CS.chart _
    have hz : (chartOfTowerSnoc hT CS.chart).lastBlockData = CS.denseCentres := hAdm.lastBlockData_eq
    rw [← h1, TowerChart.u_lastIdx, hz]
    rfl
  set ζ : Fin S.denseBlockLength → Ω := fun t' => (TS.denseBlockData j).denseCoordinate CS.denseCentres t' with hζ
  have hζR : ∀ t', ζ t' ∈ CS.chart.stageRing S.extendedTower.numBlocks := fun t' => by
    rw [hζ]; dsimp only; rw [← hcu]; exact CodimOne.CurvesInputs.chart_u_mem_topRing CS.chart _
  have hζK : ∀ t', ζ t' ∈ algClosureInCompletion S.residueField := fun t' => (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc (hζR t')).1

  set cf : Fin S.denseBlockLength → Ω := fun t' => CS.denseConnMatrix j t t' + (if t = t' then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ t) else 0) -
    (if t = t' then TS.frame.logDerivOfMonomial S.frame j CS.denseExponent else 0) with hcf
  have helLm : TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ t) ∈ CS.chart.stageRing S.extendedTower.numBlocks := helR _ (hCS.exponents_mem_lattice.2.1 t)
  have helM : TS.frame.logDerivOfMonomial S.frame j CS.denseExponent ∈ CS.chart.stageRing S.extendedTower.numBlocks := helR _ hCS.exponents_mem_lattice.2.2.2.1
  have hHv : ∀ t', CS.denseConnMatrix j t t' ∈ CS.chart.stageRing S.extendedTower.numBlocks := fun t' => hRJ (hHvR t t')
  have hA1 : ∀ t', CS.denseConnMatrix j t t' + (if t = t' then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ t) else 0) ∈ CS.chart.stageRing S.extendedTower.numBlocks :=
    fun t' => add_mem (hHv t') (by split_ifs; exacts [helLm, zero_mem _])
  have hA2 : ∀ t', (if t = t' then TS.frame.logDerivOfMonomial S.frame j CS.denseExponent else 0) ∈ CS.chart.stageRing S.extendedTower.numBlocks :=
    fun t' => by split_ifs; exacts [helM, zero_mem _]
  have hcfR : ∀ t', cf t' ∈ CS.chart.stageRing S.extendedTower.numBlocks := fun t' => sub_mem (hA1 t') (hA2 t')
  have hcfK : ∀ t', cf t' ∈ algClosureInCompletion S.residueField := fun t' => (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc (hcfR t')).1

  have hGX : CS.denseDrift j t ∈ algClosureInCompletion S.residueField ∧ InBoundaryIdeal S CS.chart (TS.chartExponents CS.completionExponent) (S.residueEvalInv (CS.denseDrift j t)) := by
    rcases hZ.2.2.1 j t with h0 | hmu
    · rw [h0, ExpansionFormula.lift_zero hSr hP.b2L1]; exact ⟨zero_mem _, inBoundaryIdeal_zero _ _⟩
    · obtain ⟨hG0, -, hxG, hxGi, -⟩ := hmu
      have hEp := hCS.powers_mem_maxIdeal.2.2.2.1 j t hG0
      set γ := addValReal (CS.denseDrift j t) with hγ
      have hγG : γ ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hEp.1
      have hlow : ∀ {a : Ω}, a ∈ (chartOfTowerSnoc hT CS.chart).restrict.stageRing (rescaledTower S.frame TS.tower TS.towerShift).numBlocks → a ∈ CS.chart.stageRing S.extendedTower.numBlocks := by
        intro a ha
        rw [TowerChart.restrict_R_of_le _ _ le_rfl] at ha
        apply hRJ
        exact TowerChart.R_monotone (chartOfTowerSnoc hT CS.chart) (Nat.le_succ _) ha
      have hy := hlow hxG
      have hγ0 : γ ≠ 0 := by
        intro h0
        have hi := hlow hxGi
        rw [h0, Curves.Local.Derivations.xpow_zero hF, one_mul] at hi
        have hn := (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hi).2
        have hGn : ‖CS.denseDrift j t‖ < 1 := by
          rcases hG t with h | h
          · exact absurd h hG0
          · exact h
        rw [norm_inv] at hn
        have hpos : 0 < ‖CS.denseDrift j t‖ := norm_pos_iff.2 hG0
        have : 1 ≤ ‖CS.denseDrift j t‖ := by
          rw [inv_le_one₀ hpos] at hn; exact hn
        linarith
      have he : CS.denseDrift j t = S.frame.valuePow γ * (S.frame.valuePow (-γ) * CS.denseDrift j t) := by
        rw [← mul_assoc, mul_comm (S.frame.valuePow γ), xpow_neg_mul hF hγG, one_mul]
      have hxK : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hγG
      refine ⟨?_, ?_⟩
      · rw [he]; exact mul_mem hxK (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hy).1
      · rw [he]; exact inBoundaryIdeal_up_xpow_mul hSr hP hc _ hγG hγ0 hEp.2 hy

  have hNs := NStar_sgm_pos hTS hCS hT hY j
  have hEpN := (hZ.2.2.2.2 j).1
  have hNsG : CS.thickErrorExponent (CS.thickShift hT j) ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hEpN.1
  set rem : Ω := (TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres t) -
    (CS.denseDrift j t + ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j t q + (if t = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ t) else 0)) *
      (TS.denseBlockData j).denseCoordinate CS.denseCentres q - TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * (TS.denseBlockData j).denseCoordinate CS.denseCentres t) with hrem
  have hr : S.frame.valuePow (-(CS.thickErrorExponent (CS.thickShift hT j))) * rem ∈ CS.chart.stageRing S.extendedTower.numBlocks := hRJ (hInX t)
  have hremE : rem = S.frame.valuePow (CS.thickErrorExponent (CS.thickShift hT j)) * (S.frame.valuePow (-(CS.thickErrorExponent (CS.thickShift hT j))) * rem) := by
    rw [← mul_assoc, mul_comm (S.frame.valuePow _), xpow_neg_mul hF hNsG, one_mul]
  have hremX : InBoundaryIdeal S CS.chart (TS.chartExponents CS.completionExponent) (S.residueEvalInv rem) := by
    rw [hremE]; exact inBoundaryIdeal_up_xpow_mul hSr hP hc _ hNsG hNs.ne' hEpN.2 hr
  have hremK : rem ∈ algClosureInCompletion S.residueField := by
    rw [hremE]; exact mul_mem (hF.valuePow_mem _ hNsG) (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc hr).1

  have hDf : (TS.denseBlockData j).derivationFn (ζ t) = TS.frame.scaledFrameAnchor S.frame j (ζ t) := by
    show derivationToFun (TS.residueFrameDeriv j) (ζ t) = _
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hζK t), hDj]
  have hsplit : TS.frame.scaledFrameAnchor S.frame j (ζ t) = CS.denseDrift j t + ∑ t', cf t' * ζ t' + rem := by
    have e1 : ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j t q + (if t = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ t) else 0)) * ζ q -
        TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * ζ t = ∑ t', cf t' * ζ t' := by
      simp only [hcf, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [hrem, ← hDf]
    have e2 : (TS.denseBlockData j).denseCoordinate CS.denseCentres = ζ := rfl
    rw [e2, ← e1]
    ring

  have hζE : ∀ t', S.residueEvalInv (ζ t') ∈ CS.finalChart := fun t' => hupR (hζR t')
  have hXNX : InBoundaryIdeal S CS.chart (TS.chartExponents CS.completionExponent) (V0 (S.residueEvalInv (ζ t)) * S.liftedMonomial CS.errorExponent) := by
    have h := inBoundaryIdeal_up_xpow_mul hSr hP hc (TS.chartExponents CS.completionExponent) hNG hN.ne' hNR (CS.chart.stageRing S.extendedTower.numBlocks).one_mem
    rw [mul_one] at h
    exact inBoundaryIdeal_mul (hV0.1 _ (hζE t)) h
  obtain ⟨bx, hbx, hbxe⟩ := inBoundaryIdeal_add (inBoundaryIdeal_add hGX.2 hremX) hXNX
  set bT : S.extendedTower.Index → E := fun p => ∑ t', if zetaIndex hT t' = p then S.residueEvalInv (cf t') else 0 with hbT
  have hbTR : ∀ p, bT p ∈ CS.finalChart := fun p =>
    Subalgebra.sum_mem _ fun t' _ => by split_ifs; exacts [hupR (hcfR t'), zero_mem _]
  refine ⟨Sum.elim bx (Sum.elim bT (fun _ => 0)), fun q => ?_, ?_, fun l => rfl, fun p hp => ?_, fun t' => ?_⟩
  · rcases q with i | p | l
    · exact hbx i
    · exact hbTR p
    · exact zero_mem _
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    have eT : ∑ p : S.extendedTower.Index, bT p * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inl p)) = ∑ t', S.residueEvalInv (cf t') * S.residueEvalInv (ζ t') := by
      have e0 : ∀ p : S.extendedTower.Index, bT p * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inl p)) =
          ∑ t', if zetaIndex hT t' = p then S.residueEvalInv (cf t') * S.residueEvalInv (CS.chart.normalizedCoord p) else 0 := fun p => by
        show bT p * S.residueEvalInv (CS.chart.normalizedCoord p) = _
        rw [hbT]; dsimp only
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t' _ => by rw [ite_mul, zero_mul]
      simp only [e0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hcu]
    have ex : ∑ i, bx i * chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inl i) = ∑ i, bx i * S.chartMonomialCoord CS.chart i := rfl
    rw [eT, ex, ← hbxe]
    have hp0 : chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inl (zetaIndex hT t))) = S.residueEvalInv (ζ t) := by
      show S.residueEvalInv (CS.chart.normalizedCoord (zetaIndex hT t)) = _; rw [hcu]
    rw [hp0, hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, (hup _ (hζK t)).2, hsplit]
    have hsumK : ∑ t', cf t' * ζ t' ∈ algClosureInCompletion S.residueField := (algClosureInCompletion S.residueField).sum_mem fun t' _ => mul_mem (hcfK t') (hζK t')
    rw [ExpansionFormula.lift_add hSr hP.b2L1 ((algClosureInCompletion S.residueField).add_mem hGX.1 hsumK) hremK,
      ExpansionFormula.lift_add hSr hP.b2L1 hGX.1 hsumK,
      setting_up_sum hSr hP.b2L1 _ _ fun t' _ => mul_mem (hcfK t') (hζK t')]
    simp only [fun t' => up_mul_of_toIsStandardRings hSr hP.b2L1 (hcfK t') (hζK t')]
    ring
  · show bT p = 0
    rw [hbT]; dsimp only
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [if_neg]
    exact fun h => hp ⟨t', h⟩
  · show residueInKappa S.frame (S.residueEval (bT (zetaIndex hT t'))) = _
    have hb : bT (zetaIndex hT t') = S.residueEvalInv (cf t') := by
      rw [hbT]; dsimp only
      simp only [(zetaIndex_injective hT).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hb, (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hP.b2L1 (hcfK t')).2]
    have hn1 := (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc (hA1 t')).2
    have hn2 := (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc (hA2 t')).2
    rw [hcf]; dsimp only
    rw [residueInKappa_sub hk1 hk2 hn1 hn2, residueInKappa_eq_of_norm_sub_lt_one hk1 hk2 (hTS.adaptedConnMatrix₁_integral j t t') (hHvH t t')]
    congr 1
    split_ifs
    · rfl
    · exact residueInKappa_zero hk1 hk2

end Foliation.AllRanks.Local.TerminalCase

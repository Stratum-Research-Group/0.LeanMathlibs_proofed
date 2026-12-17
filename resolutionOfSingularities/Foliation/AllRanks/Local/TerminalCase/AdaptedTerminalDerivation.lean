import Foliation.AllRanks.Local.TerminalCase.SharpDerivationDenseBounds

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section

theorem rhoMin_eq_sub_exponentMax {K : IntermediateField k Ω} {F : MonomialFrame K} (S3 : Curves.Local.NormalModule.DenseBlockData F) (hc2 : 0 < S3.trdeg) (M : ℝ)
    (lam : Fin S3.trdeg → ℝ) (zd : BlockData Ω S3.trdeg) (hrho : ∀ i, zd.radius i = M - lam i) :
    S3.minDenseExponent zd = M - exponentMax lam := by
  unfold Curves.Local.NormalModule.DenseBlockData.minDenseExponent
  rw [dif_pos hc2]
  obtain ⟨i0, hi0⟩ := exists_eq_exponentMax hc2 lam
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ i0)).trans (by rw [hrho, hi0])
  · exact Finset.le_inf' _ _ fun l _ => by rw [hrho]; linarith [le_exponentMax' lam l]

theorem zeta_eq_u {K : IntermediateField k Ω} {F : MonomialFrame K} (S3 : Curves.Local.NormalModule.DenseBlockData F) (cc : TowerChart F S3.towerSnocDense)
    (zd : BlockData Ω S3.trdeg) (hz : cc.lastBlockData = zd) (q : Fin S3.trdeg) :
    S3.denseCoordinate zd q = cc.normalizedCoord (S3.tower.lastIdx S3.denseBlock q) := by
  rw [cc.u_lastIdx q, hz]; rfl

open Curves.LocalToGlobal in

def TerminalDerivationAdapted {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) (CS : TerminalChartData TS) (j : Fin TS.ρ) : Prop :=
      ((TS.τ₀ + 1 : ℝ) : EReal) ≤
        derivationOrderOn (TS.denseBlockData j).towerTopField (fun a => TS.frame.scaledFrameAnchor S.frame j a - (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant a) ∧

      (∀ hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock,
        ∃ V : Derivation k (TS.denseBlockData j).denseTopField (TS.denseBlockData j).denseTopField,
          (∀ a : (TS.denseBlockData j).denseTopField, ((V a : (TS.denseBlockData j).denseTopField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) ∧
          V ∈ (chartOfTowerSnoc hT CS.chart).logDerivations ∧
          (∀ (p : (TS.denseBlockData j).towerSnocDense.Index) (s : (TS.denseBlockData j).denseTopField), (s : Ω) = (chartOfTowerSnoc hT CS.chart).normalizedCoord p →
            ((V s : (TS.denseBlockData j).denseTopField) : Ω) ∈ normLtOneInSubalgebra ((chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks)) ∧
          ∃ W ∈ (chartOfTowerSnoc hT CS.chart).logDerivations, ∀ a : (TS.denseBlockData j).denseTopField,
            ((V a : (TS.denseBlockData j).denseTopField) : Ω) - ((TS.denseBlockData j).sharpDerivationDenseFn CS.denseCentres CS.ruleList.scaleConstant a +
              ∑ i, TS.frame.scaledFrameAnchor S.frame j ((TS.denseBlockData j).denseCoordinate CS.denseCentres i) *
                (((TS.denseBlockData j).partialDenseCoordinate (chartOfTowerSnoc hT CS.chart) i a : (TS.denseBlockData j).denseTopField) : Ω)) =
            S.frame.valuePow ((TS.denseBlockData j).minDenseExponent CS.denseCentres - CS.ruleList.scaleConstant - CS.thickShift hT j) * ((W a : (TS.denseBlockData j).denseTopField) : Ω)) ∧

      (∀ hT : S.extendedTower = rescaledTower S.frame TS.tower TS.towerShift,
        ∃ V : Derivation k (TS.denseBlockData j).towerTopField (TS.denseBlockData j).towerTopField,
          (∀ a : (TS.denseBlockData j).towerTopField, ((V a : (TS.denseBlockData j).towerTopField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) ∧
          V ∈ (chartOfTowerEq hT CS.chart).logDerivations ∧
          ∀ (p : (rescaledTower S.frame TS.tower TS.towerShift).Index) (s : (TS.denseBlockData j).towerTopField), (s : Ω) = (chartOfTowerEq hT CS.chart).normalizedCoord p →
            ((V s : (TS.denseBlockData j).towerTopField) : Ω) ∈ normLtOneInSubalgebra ((chartOfTowerEq hT CS.chart).stageRing (rescaledTower S.frame TS.tower TS.towerShift).numBlocks))

open Curves.LocalToGlobal in
theorem exists_dsharpDerivation_of_thickDataCond {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) :
   ∀ (cyc : TowerChart S.frame (rescaledTower S.frame TS.tower TS.towerShift)), cyc.toBaseChart = CS.chart.toBaseChart → CS.ThickDataCond cyc →
    ∃ θ' : Derivation k (TS.denseBlockData j).towerTopField (TS.denseBlockData j).towerTopField,
      (∀ a : (TS.denseBlockData j).towerTopField, ((θ' a : (TS.denseBlockData j).towerTopField) : Ω) = (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant a) ∧
      θ' ∈ cyc.logDerivations ∧ ∀ (p : (rescaledTower S.frame TS.tower TS.towerShift).Index) (s : (TS.denseBlockData j).towerTopField), (s : Ω) = cyc.normalizedCoord p →
        ((θ' s : (TS.denseBlockData j).towerTopField) : Ω) ∈ normLtOneInSubalgebra (cyc.stageRing (rescaledTower S.frame TS.tower TS.towerShift).numBlocks) := by
  have hstd : IsStandardFramedSetup S.residueField S.frame := hTS.denseBlock_derivationFree.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, hL10, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hDF : IsStandardDenseData (TS.denseBlockData j) :=
    ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem, hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep,
      hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hDj : ∀ a : algClosureInCompletion S.residueField, (((TS.denseBlockData j).derivation a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a := (hDjT S Ξ TS hTS j).1
  have hCB : (TS.denseBlockData j).IsCoeffBound CS.ruleList.scaleConstant := hCS.ruleList_spec.2.1 j
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hb : CS.chart.toBaseChart.IsBaseChart := hc.isBaseChart
  have hGQ : ∀ {γ : ℝ}, γ ∈ CS.chart.lattice → γ ∈ divisibleValueGroup S.residueField := fun h => Curves.Local.NormalModule.chart_mem_divisibleValueGroup_of_mem_lat CS.chart hb h
  have hgamG : ∀ i, TS.frame.frameExponent i ∈ divisibleValueGroup S.residueField := hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p =>
    (AddSubmonoid.closure_le (S := (divisibleValueGroup S.residueField).toAddSubmonoid)).2
      (by rintro _ ⟨i, rfl⟩; exact hgamG i) (hTS.terminalTower_spec.2.2.1 p).1
  have hTK : (rescaledTower S.frame TS.tower TS.towerShift).IsBlockTower S.frame := hDF.maxThick.1
  have heta : (TS.denseBlockData j).flatChart.totalGap < 1 := by
    have e1 : (TS.denseBlockData j).flatChart.totalGap = TS.baseChart.totalGap := rescaledChart_eta hstd TS.tower TS.baseChart TS.towerShift hgG
    rw [e1]
    refine lt_of_lt_of_le hTS.baseChart_spec.2.1 ?_
    exact_mod_cast min_le_right TS.η₀ 1
  have hτ0 : 0 < TS.τ₀ := hTS.terminalTower_spec.2.2.2.1
  intro cyc hcyc hTh
  obtain ⟨Ry, Dsh, hgam, hkap, hdat, hDshv, hRy, -, -, -, hgamRy, hDshP⟩ := hTh
  have hgl : ∀ p, TS.towerShift p ∈ Ry.lattice := fun p =>
    (AddSubmonoid.closure_le (S := Ry.lattice.toAddSubmonoid)).2
      (by rintro _ ⟨i, rfl⟩; exact hgamRy i) (hTS.terminalTower_spec.2.2.1 p).1
  have hL : (rescaledTower S.frame TS.tower TS.towerShift).stageField S.frame (rescaledTower S.frame TS.tower TS.towerShift).numBlocks = TS.tower.stageField S.frame TS.tower.numBlocks :=
    rescaledTower_L hstd TS.tower TS.towerShift hgG TS.tower.numBlocks
  obtain ⟨θ', hθ'⟩ := exists_derivation_cast_of_eq hL (Dsh j)
  have hck : cyc.residueField = CS.chart.residueField := congrArg BaseChart.residueField hcyc
  obtain ⟨hL', hRle, hu⟩ := mem_lam_of_thickDataCond_transfer hstd hL10 TS.towerShift hgG hTK Ry hRy hgl cyc hgam (hck ▸ hkap)
    (hck ▸ hb.residueField_le) (hck ▸ hb.residueField_fg) (fun p => (hdat p).1) (fun p => (hdat p).2) (hDshP j).1 θ'
    (fun a => by
      by_cases ha : a ∈ (rescaledTower S.frame TS.tower TS.towerShift).stageField S.frame (rescaledTower S.frame TS.tower TS.towerShift).numBlocks
      · rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ' ha]; exact hθ' ⟨a, ha⟩
      · rw [Curves.Local.BoundedCase.derivationToFun_apply_of_not_mem θ' ha, Curves.Local.BoundedCase.derivationToFun_apply_of_not_mem (Dsh j) (hL ▸ ha)])
  refine ⟨θ', fun a => ?_, hL', fun p s hs => ?_⟩
  · have hDshv' : ∀ x ∈ TS.tower.stageField S.frame TS.tower.numBlocks, derivationToFun (Dsh j) x = (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant x :=
      fun x hx => (Curves.Local.BoundedCase.derivationToFun_apply_of_mem (Dsh j) hx).trans (hDshv j ⟨x, hx⟩)
    exact (hθ' a).trans (hDshv' _ (hL ▸ a.2))
  · have hs' : (s : Ω) = Ry.normalizedCoord p := hs.trans (hu p)
    have hsT : (s : Ω) ∈ TS.tower.stageField S.frame TS.tower.numBlocks := hL ▸ s.2
    have h1 := (hDshP j).2.1 p ⟨s, hsT⟩ hs'
    have e : ((θ' s : (TS.denseBlockData j).towerTopField) : Ω) = ((Dsh j ⟨s, hsT⟩ : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) :=
      (hθ' s).trans (Curves.Local.BoundedCase.derivationToFun_apply_of_mem (Dsh j) hsT)
    exact e ▸ ⟨hRle _ h1.1, h1.2⟩

open Curves.LocalToGlobal in
theorem terminalDerivationAdapted_of_pos_nz {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) (hP3 : ResidueChartAdmissible (k := k) (Ω := Ω) (E := E))
    (hnz : 0 < S.denseBlockLength) (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) (hZ : CS.DenseBlockCond hT)
    (hThick : CS.ThickDataCond (chartOfTowerSnoc hT CS.chart).restrict) : TerminalDerivationAdapted TS CS j := by
  have hstd : IsStandardFramedSetup S.residueField S.frame := hTS.denseBlock_derivationFree.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, hL10, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hDF : IsStandardDenseData (TS.denseBlockData j) :=
    ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem, hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep,
      hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hDj : ∀ a : algClosureInCompletion S.residueField, (((TS.denseBlockData j).derivation a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a := (hDjT S Ξ TS hTS j).1
  have hCB : (TS.denseBlockData j).IsCoeffBound CS.ruleList.scaleConstant := hCS.ruleList_spec.2.1 j
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hb : CS.chart.toBaseChart.IsBaseChart := hc.isBaseChart
  have hGQ : ∀ {γ : ℝ}, γ ∈ CS.chart.lattice → γ ∈ divisibleValueGroup S.residueField := fun h => Curves.Local.NormalModule.chart_mem_divisibleValueGroup_of_mem_lat CS.chart hb h
  have hgamG : ∀ i, TS.frame.frameExponent i ∈ divisibleValueGroup S.residueField := hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p =>
    (AddSubmonoid.closure_le (S := (divisibleValueGroup S.residueField).toAddSubmonoid)).2
      (by rintro _ ⟨i, rfl⟩; exact hgamG i) (hTS.terminalTower_spec.2.2.1 p).1
  have hTK : (rescaledTower S.frame TS.tower TS.towerShift).IsBlockTower S.frame := hDF.maxThick.1
  have heta : (TS.denseBlockData j).flatChart.totalGap < 1 := by
    have e1 : (TS.denseBlockData j).flatChart.totalGap = TS.baseChart.totalGap := rescaledChart_eta hstd TS.tower TS.baseChart TS.towerShift hgG
    rw [e1]
    refine lt_of_lt_of_le hTS.baseChart_spec.2.1 ?_
    exact_mod_cast min_le_right TS.η₀ 1
  have hτ0 : 0 < TS.τ₀ := hTS.terminalTower_spec.2.2.2.1
  have hL1 : (TS.denseBlockData j).IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame (TS.denseBlockData j) hDF hnz
  obtain ⟨hAdm, -, hGZ, -, hEp⟩ := hZ
  have hmin : (TS.denseBlockData j).minDenseExponent CS.denseCentres = CS.denseExponent - exponentMax TS.adaptedExponent₁ :=
    rhoMin_eq_sub_exponentMax (TS.denseBlockData j) hnz CS.denseExponent TS.adaptedExponent₁ CS.denseCentres hCS.denseRadius_eq
  have hσ : (TS.denseBlockData j).thickExponentDefect (chartOfTowerSnoc hT CS.chart) < 1 := by
    have h3 := (Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart S.residueField S.frame (TS.denseBlockData j) hDF hL1 CS.ruleList.scaleConstant CS.ruleList.scaleConstant CS.denseCentres (chartOfTowerSnoc hT CS.chart) hCB
      (Or.inr rfl) (hAdm j)).1.2.1
    exact_mod_cast lt_of_le_of_lt h3 heta
  refine ⟨Foliation.AllRanks.Local.TerminalCase.le_derivationOrderOn_sub_sharpDerivationFn hstd (TS.denseBlockData j) hDF hL1 CS.ruleList.scaleConstant CS.denseCentres (chartOfTowerSnoc hT CS.chart) hCB (hAdm j) (TS.frame.scaledFrameAnchor S.frame j) hDj
    (TS.τ₀ + 1) (by rw [hmin]; linarith [hCS.denseExponent_ge_tower]) heta.le, fun hT' => ?_, fun hT' => ?_⟩
  ·
    have hccB : (chartOfTowerSnoc hT' CS.chart).toBaseChart = CS.chart.toBaseChart := chart_cast_toBase hT' CS.chart
    have hccR : ∀ n, (chartOfTowerSnoc hT' CS.chart).stageRing n = CS.chart.stageRing n := chart_cast_R hT' CS.chart
    have hR0 : ∀ {x : Ω} (n : ℕ), x ∈ CS.chart.stageRing 0 → x ∈ (chartOfTowerSnoc hT' CS.chart).stageRing n := fun n h =>
      Curves.Local.NormalModule.chart_R_mono (chartOfTowerSnoc hT' CS.chart) (Nat.zero_le n) (by rw [hccR]; exact h)
    obtain ⟨θ', hθ'v, hθ'L, hθ'u⟩ := exists_dsharpDerivation_of_thickDataCond hTS hCS j hDjT (chartOfTowerSnoc hT' CS.chart).restrict hccB hThick
    have hcc : (chartOfTowerSnoc hT' CS.chart).IsTowerChart := (hAdm j).isChart
    have hTz : (TS.denseBlockData j).towerSnocDense.IsBlockTower S.frame := ((TS.denseBlockData j).tower.isTower_snoc_iff (TS.denseBlockData j).denseBlock S.frame).2 ⟨hDF.maxThick.1, hL1.1⟩
    have hRn : ∀ {x : Ω}, x ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks → ‖x‖ ≤ 1 := fun hx =>
      (((hL7 (TS.denseBlockData j).towerSnocDense hTz (chartOfTowerSnoc hT' CS.chart) hcc).2 (TS.denseBlockData j).towerSnocDense.numBlocks le_rfl).1 hx).2

    obtain ⟨-, hform, -, hHvR, hel, hGs⟩ := hP3 S Ξ TS hTS CS hCS hT' j
    have hNs := (hEp j).1
    have hNsg : CS.thickErrorExponent (CS.thickShift hT' j) ∈ divisibleValueGroup S.residueField := hGQ hNs.1
    have hσ'' : CS.thickShift hT' j < 1 := hσ
    have hNspos : 0 < CS.thickErrorExponent (CS.thickShift hT' j) := by
      unfold TerminalChartData.thickErrorExponent; linarith [hCS.denseExponent_large, hσ'']
    have hxNs1 : ‖S.frame.valuePow (CS.thickErrorExponent (CS.thickShift hT' j))‖ < 1 := by
      rw [Curves.Local.BoundedCase.norm_xpow_eq_exp hF hNsg]
      exact (Real.exp_lt_exp.2 (by linarith : -(CS.thickErrorExponent (CS.thickShift hT' j)) < 0)).trans_eq Real.exp_zero
    have hζ : ∀ q, (TS.denseBlockData j).denseCoordinate CS.denseCentres q = (chartOfTowerSnoc hT' CS.chart).normalizedCoord ((TS.denseBlockData j).tower.lastIdx (TS.denseBlockData j).denseBlock q) :=
      zeta_eq_u (TS.denseBlockData j) (chartOfTowerSnoc hT' CS.chart) CS.denseCentres (hAdm j).lastBlockData_eq
    have hζR : ∀ q, (TS.denseBlockData j).denseCoordinate CS.denseCentres q ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := fun q => by
      rw [hζ]
      exact Curves.Local.NormalModule.chart_R_mono _ ((TS.denseBlockData j).tower.lastIdx (TS.denseBlockData j).denseBlock q).1.isLt (Curves.Local.NormalModule.chart_u_mem_R_succ _ _)
    have hζn : ∀ q, ‖(TS.denseBlockData j).denseCoordinate CS.denseCentres q‖ < 1 := fun q =>
      Foliation.AllRanks.Local.TerminalCase.norm_sub_div_valuePow_lt_one hF ((hCS.denseCentres_spec.1 q).2.1) ((hCS.denseCentres_spec.1 q).2.2)
    have hGR : ∀ i, CS.denseDrift j i ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := by
      intro i
      rcases hGZ j i with h0 | ⟨hne, -, hmul, -, -⟩
      · rw [h0]; exact zero_mem _
      · have hEpG := hCS.powers_mem_maxIdeal.2.2.2.1 j i hne
        have hγ : addValReal (CS.denseDrift j i) ∈ divisibleValueGroup S.residueField := hGQ hEpG.1
        rw [TowerChart.restrict_R_of_le (chartOfTowerSnoc hT' CS.chart) _ le_rfl] at hmul
        have hmul' := Curves.Local.NormalModule.chart_R_mono (chartOfTowerSnoc hT' CS.chart) (Nat.le_succ _) hmul
        have e : CS.denseDrift j i = S.frame.valuePow (addValReal (CS.denseDrift j i)) * (S.frame.valuePow (-addValReal (CS.denseDrift j i)) * CS.denseDrift j i) := by
          rw [← mul_assoc, mul_comm (S.frame.valuePow _), Curves.Local.NormalModule.xpow_neg_mul_xpow hF hγ, one_mul]
        rw [e]; exact mul_mem (hR0 _ hEpG.2) hmul'
    have hDz : ∀ l : Fin S.denseBlockLength, (TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres l) ∈ normLtOneInSubalgebra ((chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks) := by
      intro l
      set Ei := CS.denseDrift j l + ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j l q + (if l = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ l) else 0)) *
          (TS.denseBlockData j).denseCoordinate CS.denseCentres q - TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * (TS.denseBlockData j).denseCoordinate CS.denseCentres l with hEi
      have hr := hform l
      set r := S.frame.valuePow (-(CS.thickErrorExponent (CS.thickShift hT' j))) * ((TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres l) - Ei) with hrdef
      have hrR : r ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := hr
      have e : (TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres l) = Ei + S.frame.valuePow (CS.thickErrorExponent (CS.thickShift hT' j)) * r := by
        rw [hrdef, ← mul_assoc, mul_comm (S.frame.valuePow _), Curves.Local.NormalModule.xpow_neg_mul_xpow hF hNsg, one_mul]; ring
      have helR : ∀ g ∈ CS.chart.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := hel
      have hcoefR : ∀ q, CS.denseConnMatrix j l q + (if l = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ l) else 0) ∈
          (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := fun q => by
        refine add_mem (hHvR l q) ?_
        split_ifs
        · exact helR _ (hCS.exponents_mem_lattice.2.1 l)
        · exact zero_mem _
      have hMR := helR _ hCS.exponents_mem_lattice.2.2.2.1
      have hsumR : ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j l q + (if l = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ l) else 0)) *
          (TS.denseBlockData j).denseCoordinate CS.denseCentres q ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks :=
        Subalgebra.sum_mem _ fun q _ => mul_mem (hcoefR q) (hζR q)
      have hEiR : Ei ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks :=
        sub_mem (add_mem (hGR l) hsumR) (mul_mem hMR (hζR l))
      have hxR : S.frame.valuePow (CS.thickErrorExponent (CS.thickShift hT' j)) ∈ (chartOfTowerSnoc hT' CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := hR0 _ hNs.2
      rw [e]
      refine ⟨add_mem hEiR (mul_mem hxR hrR), ?_⟩
      have hGn : ‖CS.denseDrift j l‖ < 1 := by
        rcases hGs l with h0 | h1
        · rw [h0, norm_zero]; exact one_pos
        · exact h1
      have hsn : ‖∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j l q + (if l = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ l) else 0)) *
          (TS.denseBlockData j).denseCoordinate CS.denseCentres q‖ < 1 :=
        Curves.Local.BoundedCase.ultrametric_norm_sum_lt_one _ _ fun q _ => by
          rw [mul_comm]; exact Curves.Local.BoundedCase.norm_mul_lt_one_of_lt_of_le (hζn q) (hRn (hcoefR q))
      have hMn : ‖TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * (TS.denseBlockData j).denseCoordinate CS.denseCentres l‖ < 1 := by
        rw [mul_comm]; exact Curves.Local.BoundedCase.norm_mul_lt_one_of_lt_of_le (hζn l) (hRn hMR)
      have hEin : ‖Ei‖ < 1 := by
        rw [hEi, sub_eq_add_neg]
        exact Curves.Local.BoundedCase.ultrametric_norm_add_lt_one (Curves.Local.BoundedCase.ultrametric_norm_add_lt_one hGn hsn) (by rw [norm_neg]; exact hMn)
      exact Curves.Local.BoundedCase.ultrametric_norm_add_lt_one hEin (Curves.Local.BoundedCase.norm_mul_lt_one_of_lt_of_le hxNs1 (hRn hrR))

    have hN := (hEp j).2.1
    have hNeq : CS.denseExponent - exponentMax TS.adaptedExponent₁ - CS.ruleList.scaleConstant - CS.thickShift hT' j =
        (TS.denseBlockData j).minDenseExponent CS.denseCentres - CS.ruleList.scaleConstant - (TS.denseBlockData j).thickExponentDefect (chartOfTowerSnoc hT' CS.chart) := by
      rw [hmin]; rfl
    rw [hNeq] at hN
    have hσ' : (TS.denseBlockData j).thickExponentDefect (chartOfTowerSnoc hT' CS.chart) < 1 := hσ
    exact exists_extension_mem_lam_of_dsharp_mem_lam hstd (TS.denseBlockData j) hDF hL1 CS.ruleList.scaleConstant CS.denseCentres (chartOfTowerSnoc hT' CS.chart) hCB (hAdm j) hCS.denseCentres_spec.1
      (TS.frame.scaledFrameAnchor S.frame j) hDj θ' hθ'v hθ'L hθ'u hDz (hR0 0 hN.2)
      (by rw [hmin]; linarith [hCS.denseExponent_ge_tower, hσ', hτ0]) (hGQ hN.1)
  · exfalso
    have h1 := congrArg BlockTower.numBlocks (hT'.symm.trans hT)
    simp [BlockTower.snoc] at h1

open Curves.LocalToGlobal in
theorem terminalDerivationAdapted_of_nz_eq_zero {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E))
    (hnz : S.denseBlockLength = 0) (hT : S.extendedTower = rescaledTower S.frame TS.tower TS.towerShift) (hThick : CS.ThickDataCond (chartOfTowerEq hT CS.chart)) : TerminalDerivationAdapted TS CS j := by
  have hstd : IsStandardFramedSetup S.residueField S.frame := hTS.denseBlock_derivationFree.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, hL10, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hDF : IsStandardDenseData (TS.denseBlockData j) :=
    ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem, hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep,
      hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hDj : ∀ a : algClosureInCompletion S.residueField, (((TS.denseBlockData j).derivation a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a := (hDjT S Ξ TS hTS j).1
  have hCB : (TS.denseBlockData j).IsCoeffBound CS.ruleList.scaleConstant := hCS.ruleList_spec.2.1 j
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hb : CS.chart.toBaseChart.IsBaseChart := hc.isBaseChart
  have hGQ : ∀ {γ : ℝ}, γ ∈ CS.chart.lattice → γ ∈ divisibleValueGroup S.residueField := fun h => Curves.Local.NormalModule.chart_mem_divisibleValueGroup_of_mem_lat CS.chart hb h
  have hgamG : ∀ i, TS.frame.frameExponent i ∈ divisibleValueGroup S.residueField := hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p =>
    (AddSubmonoid.closure_le (S := (divisibleValueGroup S.residueField).toAddSubmonoid)).2
      (by rintro _ ⟨i, rfl⟩; exact hgamG i) (hTS.terminalTower_spec.2.2.1 p).1
  have hTK : (rescaledTower S.frame TS.tower TS.towerShift).IsBlockTower S.frame := hDF.maxThick.1
  have heta : (TS.denseBlockData j).flatChart.totalGap < 1 := by
    have e1 : (TS.denseBlockData j).flatChart.totalGap = TS.baseChart.totalGap := rescaledChart_eta hstd TS.tower TS.baseChart TS.towerShift hgG
    rw [e1]
    refine lt_of_lt_of_le hTS.baseChart_spec.2.1 ?_
    exact_mod_cast min_le_right TS.η₀ 1
  have hτ0 : 0 < TS.τ₀ := hTS.terminalTower_spec.2.2.2.1
  have hLJ : (TS.denseBlockData j).towerTopField = algClosureInCompletion S.residueField := by
    have h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hTS.isStdG.toIsStandardRings.extendedTower_spec.2.2.2.2.2.2
    rw [hT] at h
    exact h
  have K0 := Foliation.AllRanks.Local.TerminalCase.sharpDerivationFn_eq_derivationFn_of_towerTopField_eq hstd (TS.denseBlockData j) hDF hLJ CS.ruleList.scaleConstant CS.denseCentres hCB
  have hDfd : ∀ a ∈ (TS.denseBlockData j).towerTopField, (TS.denseBlockData j).derivationFn a = TS.frame.scaledFrameAnchor S.frame j a := fun a ha => by
    unfold Curves.Local.NormalModule.DenseBlockData.derivationFn
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hLJ ▸ ha)]
    exact hDj ⟨a, hLJ ▸ ha⟩
  refine ⟨?_, fun hT' => ?_, fun hT' => ?_⟩
  · refine le_iInf fun h => le_iInf fun hh => ?_
    have h0 : TS.frame.scaledFrameAnchor S.frame j (h : Ω) - (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant h = 0 := by
      rw [K0 _ h.2, hDfd _ h.2, sub_self]
    show ((TS.τ₀ + 1 : ℝ) : EReal) ≤ addVal (TS.frame.scaledFrameAnchor S.frame j (h : Ω) - (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant h) - addVal (h : Ω)
    rw [h0]
    have hh' : (h : Ω) ≠ 0 := fun e => hh (Subtype.ext e)
    have hn0 : addVal (0 : Ω) = ⊤ := by unfold addVal; simp
    rw [hn0]
    unfold addVal
    rw [if_neg hh', EReal.top_sub_coe]
    exact le_top
  · exfalso
    have h1 := congrArg BlockTower.numBlocks (hT'.symm.trans hT)
    simp [BlockTower.snoc] at h1
  · have hcyB : (chartOfTowerEq hT' CS.chart).toBaseChart = CS.chart.toBaseChart := chart_cast_toBase hT' CS.chart
    obtain ⟨θ', hθ'v, hθ'L, hθ'u⟩ := exists_dsharpDerivation_of_thickDataCond hTS hCS j hDjT (chartOfTowerEq hT' CS.chart) hcyB hThick
    refine ⟨θ', fun a => ?_, hθ'L, hθ'u⟩
    rw [hθ'v a, K0 _ a.2, hDfd _ a.2]

end

open TerminalCase in

theorem terminalDerivation_adapted_of_zBlockDerivFormula (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) (hP3 : ResidueChartAdmissible (k := k) (Ω := Ω) (E := E)) :
    ResidueFrameDerivInLattice (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS CS hCS j
  rcases hCS.tower_shape with ⟨hnz, hT, hZ, hThick⟩ | ⟨hnz, hT, hThick⟩
  · exact terminalDerivationAdapted_of_pos_nz hTS hCS j hDjT hP3 hnz hT hZ hThick
  · exact terminalDerivationAdapted_of_nz_eq_zero hTS hCS j hDjT hnz hT hThick

end Foliation.AllRanks.Local.TerminalCase

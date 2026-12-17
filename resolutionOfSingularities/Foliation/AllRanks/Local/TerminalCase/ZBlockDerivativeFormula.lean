import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockAnyDerivationProofs
import Foliation.Curves.Local.NormalModule.UnboundedCaseLemmas

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Cast

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem chart_cast_toBase {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) :
    (h ▸ c : TowerChart F T2).toBaseChart = c.toBaseChart := by
  subst h; rfl

theorem chart_cast_R {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) (n : ℕ) :
    (h ▸ c : TowerChart F T2).stageRing n = c.stageRing n := by
  subst h; rfl

theorem chart_cast_isChart {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) (hc : c.IsTowerChart) :
    (h ▸ c : TowerChart F T2).IsTowerChart := by
  subst h; exact hc

end Cast

section Lmax

theorem le_exponentMax' {q : ℕ} (lam : Fin q → ℝ) (i : Fin q) : lam i ≤ exponentMax lam :=
  le_ciSup (Set.finite_range lam).bddAbove i

theorem exists_eq_exponentMax {q : ℕ} (hq : 0 < q) (lam : Fin q → ℝ) : ∃ i, lam i = exponentMax lam := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := lam)
  exact ⟨i, hi⟩

end Lmax

theorem logDerivXPow_eq_el {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} {j : Fin TS.ρ}
    (hF : S.frame.IsMonomialFrame) (hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a)
    {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : (TS.denseBlockData j).logDerivXPow γ = TS.frame.logDerivOfMonomial S.frame j γ := by
  have hx : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := hF.valuePow_mem γ hγ
  unfold Curves.Local.NormalModule.DenseBlockData.logDerivXPow Curves.Local.NormalModule.DenseBlockData.derivationFn TerminalFrame.logDerivOfMonomial
  unfold derivationToFun
  rw [dif_pos hx]
  exact congrArg (· / S.frame.valuePow γ) (hDj ⟨_, hx⟩)

theorem zBlockDerivFormula_of_derivIdentification (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) (hL11 : DenseBlockIntegral (k := k) (Ω := Ω) (E := E)) :
    ResidueChartAdmissible (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS CS hCS hT j
  have hnz : 0 < S.denseBlockLength := by
    rcases hCS.tower_shape with ⟨h, -⟩ | ⟨-, hT', -⟩
    · exact h
    · exfalso
      have h1 := congrArg BlockTower.numBlocks (hT'.symm.trans hT)
      simp [BlockTower.snoc] at h1
  have hZ : CS.DenseBlockCond hT := by
    rcases hCS.tower_shape with ⟨-, hT', hZ, -⟩ | ⟨h0, -⟩
    · exact hZ
    · omega
  obtain ⟨hAdm, -, -, hHvZ, hEp⟩ := hZ
  have hDF : ∀ j', IsStandardDenseData (TS.denseBlockData j') := fun _ =>
    ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem, hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep, hTS.denseBlock_derivationFree.z_span,
      hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hstd : IsStandardFramedSetup S.residueField S.frame := hTS.denseBlock_derivationFree.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hxK : ∀ γ ∈ divisibleValueGroup S.residueField, S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := fun γ hγ => hF.valuePow_mem γ hγ
  have hL1 : ∀ j', (TS.denseBlockData j').IsInfiniteBreadthBlock := fun j' => Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame _ (hDF j') hnz
  have hCB : ∀ j', (TS.denseBlockData j').IsCoeffBound CS.ruleList.scaleConstant := hCS.ruleList_spec.2.1
  have hC0 : 0 ≤ CS.ruleList.scaleConstant := (hCB j).2.1
  have hcc : (chartOfTowerSnoc hT CS.chart).IsTowerChart := (hAdm j).isChart
  have hccB : (chartOfTowerSnoc hT CS.chart).toBaseChart = CS.chart.toBaseChart := chart_cast_toBase hT CS.chart
  have hccR : ∀ n, (chartOfTowerSnoc hT CS.chart).stageRing n = CS.chart.stageRing n := chart_cast_R hT CS.chart
  have hccLat : (chartOfTowerSnoc hT CS.chart).lattice = CS.chart.lattice := congrArg BaseChart.lattice hccB
  have hcL : ∀ x, x ∈ CS.chart.lattice → x ∈ (chartOfTowerSnoc hT CS.chart).lattice := fun x h => hccLat ▸ h
  have hb : CS.chart.toBaseChart.IsBaseChart := by rw [← hccB]; exact hcc.isBaseChart
  have hGQ : ∀ {γ : ℝ}, γ ∈ CS.chart.lattice → γ ∈ divisibleValueGroup S.residueField := fun h => Curves.Local.NormalModule.chart_mem_divisibleValueGroup_of_mem_lat CS.chart hb h
  have hR0 : ∀ {x : Ω} (n : ℕ), x ∈ CS.chart.stageRing 0 → x ∈ (chartOfTowerSnoc hT CS.chart).stageRing n := fun n h =>
    Curves.Local.NormalModule.chart_R_mono (chartOfTowerSnoc hT CS.chart) (Nat.zero_le n) (by rw [hccR]; exact h)
  have hmax := le_exponentMax' TS.adaptedExponent₁
  have hatt := exists_eq_exponentMax hnz TS.adaptedExponent₁

  have gen := fun j' => Foliation.AllRanks.Local.DenseDecomposition.minDenseExponent_eq_and_denseCoordinateDerivativeExpansion_of_radius_eq_sub (TS.denseBlockData j') hnz CS.ruleList.scaleConstant CS.denseExponent (exponentMax TS.adaptedExponent₁) (exponentSpread TS.adaptedExponent₁) TS.adaptedExponent₁
    CS.denseCentres (chartOfTowerSnoc hT CS.chart) hCS.denseRadius_eq hmax hatt
    (Foliation.AllRanks.Local.DenseDecomposition.denseCoordinateDerivativeExpansionForAllData S.residueField S.frame (TS.denseBlockData j') (hDF j') (hL1 j') _ _ _ _) (hCB j') CS.ruleList.scaleConstant (Or.inr rfl) (hAdm j')
    (hcL _ (hEp j').1.1) (fun i q => hR0 0 (hCS.powers_mem_maxIdeal.2.2.1 i q).2)
  have hCevL : CS.evalConst ∈ (chartOfTowerSnoc hT CS.chart).lattice := hcL _ hCS.evalConst_spec.2.1
  have hCev0 : 0 ≤ CS.evalConst := by linarith [hCS.evalConst_spec.2.2]

  have hCevX : ∀ (j' : Fin TS.ρ) (h : Ω), (TS.denseBlockData j').InXPowMulChart (chartOfTowerSnoc hT CS.chart)
      (-(2 * CS.ruleList.scaleConstant + (TS.denseBlockData j').thickExponentDefect (chartOfTowerSnoc hT CS.chart))) h →
      S.frame.valuePow CS.evalConst * h ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j').towerSnocDense.numBlocks := by
    intro j' h hh
    have he := (hEp j').2.2
    have h1 : CS.evalConst - 2 * CS.ruleList.scaleConstant - CS.thickShift hT j' ∈ divisibleValueGroup S.residueField := hGQ he.1
    have h2 : -(-(2 * CS.ruleList.scaleConstant + (TS.denseBlockData j').thickExponentDefect (chartOfTowerSnoc hT CS.chart))) ∈ divisibleValueGroup S.residueField := by
      have e : -(-(2 * CS.ruleList.scaleConstant + (TS.denseBlockData j').thickExponentDefect (chartOfTowerSnoc hT CS.chart))) =
          CS.evalConst - (CS.evalConst - 2 * CS.ruleList.scaleConstant - CS.thickShift hT j') := by unfold TerminalChartData.thickShift; ring
      rw [e]; exact sub_mem hCS.evalConst_spec.1 h1
    have e : CS.evalConst = (CS.evalConst - 2 * CS.ruleList.scaleConstant - CS.thickShift hT j') +
        -(-(2 * CS.ruleList.scaleConstant + (TS.denseBlockData j').thickExponentDefect (chartOfTowerSnoc hT CS.chart))) := by unfold TerminalChartData.thickShift; ring
    have hx : S.frame.valuePow CS.evalConst = S.frame.valuePow (CS.evalConst - 2 * CS.ruleList.scaleConstant - CS.thickShift hT j') *
        S.frame.valuePow (-(-(2 * CS.ruleList.scaleConstant + (TS.denseBlockData j').thickExponentDefect (chartOfTowerSnoc hT CS.chart)))) := by
      rw [← Curves.Local.NormalModule.xpow_add_of_mem_divisibleValueGroup hF h1 h2, ← e]
    rw [hx, mul_assoc]
    exact ((chartOfTowerSnoc hT CS.chart).stageRing _).mul_mem (hR0 _ he.2) hh
  have hCevg : ∀ j' i, S.frame.valuePow CS.evalConst * (TS.denseBlockData j').derivationOfDenseDifference CS.denseCentres i ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j').towerSnocDense.numBlocks :=
    fun j' i => hCevX j' _ ((gen j').2.1 i)
  have hCevB : ∀ j' i q, S.frame.valuePow CS.evalConst * (TS.denseBlockData j').approxConnectionEntry CS.denseCentres i q ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j').towerSnocDense.numBlocks :=
    fun j' i q => hCevX j' _ ((gen j').2.2.1 i q)

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hAz : ∀ j', (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j').towerSnocDense.numBlocks ≤ (TS.denseBlockData j').denseHenselAlgebra CS.denseCentres := by
    intro j'
    have hTw : (TS.denseBlockData j').towerSnocDense.IsBlockTower S.frame :=
      ((TS.denseBlockData j').tower.isTower_snoc_iff (TS.denseBlockData j').denseBlock S.frame).2 ⟨(hDF j').maxThick.1, (hL1 j').1⟩
    have := (hL7 (TS.denseBlockData j').towerSnocDense hTw (chartOfTowerSnoc hT CS.chart) hcc).1 (TS.denseBlockData j').denseLevel
    rw [Curves.Local.NormalModule.DenseBlockData.Ad_last_eq_Az (S := TS.denseBlockData j') (chartOfTowerSnoc hT CS.chart), (hAdm j').lastBlockData_eq] at this
    exact this
  have L11 := hL11 S Ξ TS hTS CS.denseExponent CS.ruleList.scaleConstant CS.denseCentres hCS.denseExponent_mem_divisibleValueGroup hCB hCS.ruleList_spec.2.2 hCS.denseRadius_eq hCS.denseCentres_spec.1 hCS.denseCentres_spec.2
    hCS.denseExponent_clears_denominators hCS.denseExponent_ge_tower hCS.denseExponent_large CS.evalConst hCS.evalConst_spec.1 hCS.evalConst_spec.2.2
    (fun j' i => ⟨hAz j' (hCevg j' i), fun q => hAz j' (hCevB j' i q)⟩)

  have hDj := (hDjT S Ξ TS hTS j).1
  have hel : ∀ {γ : ℝ}, γ ∈ divisibleValueGroup S.residueField → (TS.denseBlockData j).logDerivXPow γ = TS.frame.logDerivOfMonomial S.frame j γ :=
    fun hγ => logDerivXPow_eq_el hF hDj hγ
  have hRJ : CS.chart.stageRing S.extendedTower.numBlocks = (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := by
    rw [hccR]; exact congrArg CS.chart.stageRing (congrArg BlockTower.numBlocks hT)
  obtain ⟨-, -, -, hmain⟩ := gen j
  obtain ⟨-, hD⟩ := hmain CS.evalConst hCevL hCev0 (hCevg j) (hCevB j)
  refine ⟨hAdm j, fun i => ?_, fun i q => (L11 j i q).1, fun i q => ?_, fun g hg => ?_, fun i => (L11 j i ⟨0, hnz⟩).2.2⟩
  ·
    have hM := hCS.denseExponent_mem_divisibleValueGroup
    have hl := hTS.adaptedExponent₁_mem_divisibleValueGroup i
    have hell : (TS.denseBlockData j).logDerivativeOfMonomial CS.denseCentres i = TS.frame.logDerivOfMonomial S.frame j CS.denseExponent - TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) := by
      have e1 : (TS.denseBlockData j).logDerivativeOfMonomial CS.denseCentres i = (TS.denseBlockData j).logDerivXPow (CS.denseExponent + -TS.adaptedExponent₁ i) := by
        unfold Curves.Local.NormalModule.DenseBlockData.logDerivativeOfMonomial Curves.Local.NormalModule.DenseBlockData.logDerivXPow; rw [hCS.denseRadius_eq i, sub_eq_add_neg]
      have e2 : (TS.denseBlockData j).logDerivXPow (TS.adaptedExponent₁ i + -TS.adaptedExponent₁ i) = (TS.denseBlockData j).logDerivXPow (TS.adaptedExponent₁ i) +
          (TS.denseBlockData j).logDerivXPow (-TS.adaptedExponent₁ i) := (TS.denseBlockData j).logDerivXPow_add hF hxK hl (neg_mem hl)
      rw [add_neg_cancel, (TS.denseBlockData j).logDerivXPow_zero hF] at e2
      rw [e1, (TS.denseBlockData j).logDerivXPow_add hF hxK hM (neg_mem hl), ← hel hM, ← hel hl]
      linear_combination -e2
    have hsum : (∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j i q + (if i = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) else 0)) *
        (TS.denseBlockData j).denseCoordinate CS.denseCentres q) = (∑ q : Fin S.denseBlockLength, CS.denseConnMatrix j i q * (TS.denseBlockData j).denseCoordinate CS.denseCentres q) +
        TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) * (TS.denseBlockData j).denseCoordinate CS.denseCentres i := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e : (TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres i) -
          (CS.denseDrift j i + ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j i q + (if i = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) else 0)) *
            (TS.denseBlockData j).denseCoordinate CS.denseCentres q - TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * (TS.denseBlockData j).denseCoordinate CS.denseCentres i) =
        (TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres i) - ((TS.denseBlockData j).normalizedEvalDerivative CS.denseCentres CS.evalConst i +
          ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) CS.denseCentres CS.evalConst i q * (TS.denseBlockData j).denseCoordinate CS.denseCentres q -
          (TS.denseBlockData j).logDerivativeOfMonomial CS.denseCentres i * (TS.denseBlockData j).denseCoordinate CS.denseCentres i) := by
      have hs2 : (∑ q : Fin S.denseBlockLength, CS.denseConnMatrix j i q * (TS.denseBlockData j).denseCoordinate CS.denseCentres q) =
          ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) CS.denseCentres CS.evalConst i q * (TS.denseBlockData j).denseCoordinate CS.denseCentres q := rfl
      rw [hsum, hell, hs2]; unfold TerminalChartData.denseDrift; ring
    rw [e]
    exact hD i
  ·
    obtain ⟨hres, hR⟩ := hHvZ j i q
    have hres' : Curves.Local.NormalModule.residueInKappa S.frame (CS.denseConnMatrix j i q) ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks :=
      hR0 _ (Curves.Local.NormalModule.chart_kap_subset_R_zero CS.chart hres)
    have hsplit : CS.denseConnMatrix j i q = Curves.Local.NormalModule.residueInKappa S.frame (CS.denseConnMatrix j i q) + CS.denseConnMatrixRemainder j i q := by
      unfold TerminalChartData.denseConnMatrixRemainder; ring
    rw [hsplit]
    refine ((chartOfTowerSnoc hT CS.chart).stageRing _).add_mem hres' ?_
    rcases hR with h0 | ⟨hne, hγL, hmul, -, -⟩
    · rw [h0]; exact ((chartOfTowerSnoc hT CS.chart).stageRing _).zero_mem
    · have hγ : addValReal (CS.denseConnMatrixRemainder j i q) ∈ divisibleValueGroup S.residueField := hGQ (hCS.powers_mem_maxIdeal.2.2.2.2.1 j i q hne).1
      have hxγ := hR0 (TS.denseBlockData j).towerSnocDense.numBlocks (hCS.powers_mem_maxIdeal.2.2.2.2.1 j i q hne).2
      rw [TowerChart.restrict_R_of_le (chartOfTowerSnoc hT CS.chart) _ le_rfl] at hmul
      have hmul' := Curves.Local.NormalModule.chart_R_mono (chartOfTowerSnoc hT CS.chart) (Nat.le_succ _) hmul
      have e : CS.denseConnMatrixRemainder j i q = S.frame.valuePow (addValReal (CS.denseConnMatrixRemainder j i q)) *
          (S.frame.valuePow (-addValReal (CS.denseConnMatrixRemainder j i q)) * CS.denseConnMatrixRemainder j i q) := by
        rw [← mul_assoc, mul_comm (S.frame.valuePow _), Curves.Local.NormalModule.xpow_neg_mul_xpow hF hγ, one_mul]
      rw [e]
      exact ((chartOfTowerSnoc hT CS.chart).stageRing _).mul_mem hxγ hmul'
  ·
    haveI : CharZero k := hstd.1.1
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    have hRat : ∀ q : ℚ, (q : Ω) ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := fun q => by
      have := ((chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks).algebraMap_mem (q : k)
      rwa [map_ratCast] at this
    have hvx : ∀ l, addValReal (S.frame.valueCoord l) ∈ divisibleValueGroup S.residueField := fun l =>
      Submodule.subset_span ⟨S.frame.valueCoord l, ⟨hF.valueCoord_mem l, hF.valueCoord_ne_zero l⟩, rfl⟩
    have hgen : ∀ l, (TS.denseBlockData j).logDerivXPow (CS.chart.exponent l) ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := by
      intro l
      obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span _ (hb.exponent_mem l))
      have e : CS.chart.exponent l = ∑ i, (w i : ℝ) * addValReal (S.frame.valueCoord i) := by
        rw [← hw]; exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]
      rw [e, logDerivXPow_rat_combination (TS.denseBlockData j) (hDF j) hxK w _ hvx]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hRat _) ?_
      rw [hel (hvx i)]
      unfold TerminalFrame.logDerivOfMonomial
      rw [hF.valuePow_valueCoord i]
      have := (hCS.frameCoeff_integral j).1 i
      rw [hRJ] at this
      exact this
    have key : ∀ g ∈ CS.chart.lattice, (TS.denseBlockData j).logDerivXPow g ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks := by
      intro g hg
      have hg' : g ∈ AddSubgroup.closure (Set.range CS.chart.exponent) := hg
      induction hg' using AddSubgroup.closure_induction with
      | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hgen l
      | zero => rw [(TS.denseBlockData j).logDerivXPow_zero hF]; exact zero_mem _
      | add x y hx hy ihx ihy =>
          rw [(TS.denseBlockData j).logDerivXPow_add hF hxK (hGQ hx) (hGQ hy)]; exact add_mem (ihx hx) (ihy hy)
      | neg x hx ih =>
          have e := (TS.denseBlockData j).logDerivXPow_add hF hxK (hGQ hx) (neg_mem (hGQ hx))
          rw [add_neg_cancel, (TS.denseBlockData j).logDerivXPow_zero hF] at e
          have e' : (TS.denseBlockData j).logDerivXPow (-x) = -(TS.denseBlockData j).logDerivXPow x := by linear_combination -e
          rw [e']; exact neg_mem (ih hx)
    rw [← hel (hGQ hg)]; exact key g hg
end Foliation.AllRanks.Local.TerminalCase

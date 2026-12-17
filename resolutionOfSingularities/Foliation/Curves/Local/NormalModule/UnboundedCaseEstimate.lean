import Foliation.Curves.Local.NormalModule.UnboundedCaseLemmas

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

theorem rescaledDerivationGoodWithUnit_of_admissible (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hL4p : BlockRingHenselisationAndEvaluation K F)
    (C e M : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense)
    (hL3 : S.AdmissibleChartFrames C 0 zd c) (hL4 : S.DerivationDecomposition C zd) (hL6 : S.DhatGrowthBounds C zd) (hL13 : S.ApproxConnectionMatrixBounds C 0 zd c)
    (hCB : S.IsCoeffBound C) (l0 : Fin S.trdeg)
    (hl0 : addVal (S.derivationDefect l0) = e)
    (hMbig : ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal)) (hρ : ∀ l, zd.radius l = M)
    (hadm : S.IsAdmissibleChart C 0 zd c) {Cev : ℝ} (hCevg : Cev ∈ divisibleValueGroup K) (hCev0 : 0 ≤ Cev)
    (hgAz : ∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) (hreq : S.UnboundedChartRequirement C M e Cev zd c) :
    S.RescaledDerivationGoodWithUnit M e zd c := by
  haveI : CharZero k := hS.standard.1.1
  have X : S.StandingChartFacts c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.base_isBase
  have L3 := hL3 hCB (Or.inl rfl) hadm
  have L13 := hL13 hCB (Or.inl rfl) hadm
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have L4 := hL4 hCB hzd
  have L6 := hL6 hCB
  have hc2 : 0 < S.trdeg := hL1.1.1
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hC0 : 0 ≤ C := hCB.2.1

  have heta : S.flatChart.totalGap = ((∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) : ℝ) : EReal) :=
    chart_eta_eq_sum_of_thick hS.tower_maxThick.2.1 S.flatChart
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) := ⟨_, rfl⟩
  rw [← hη0] at heta
  have hMb : |e| + C + 1 + η0 < M := by
    rw [heta, ← EReal.coe_add] at hMbig; exact EReal.coe_lt_coe_iff.1 hMbig
  have hσ0 : 0 ≤ S.thickExponentDefect c := L3.1.1
  have hση : S.thickExponentDefect c ≤ η0 := by
    have := L3.1.2.1; rw [heta] at this; exact EReal.coe_le_coe_iff.1 this
  have hee : e ≤ |e| := le_abs_self e

  have hρmin : S.minDenseExponent zd = M := by
    unfold minDenseExponent; rw [dif_pos hc2]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, hc2⟩)).trans (hρ _).le)
      (Finset.le_inf' _ _ fun l _ => (hρ l).ge)
  have hMlat : M ∈ c.lattice := hρmin ▸ hadm.minDenseExponent_mem_lat
  have hMg := X.mem_divisibleValueGroup_of_mem_lat hMlat
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 X.isChart).1
  have hσlat : S.thickExponentDefect c ∈ c.lattice :=
    sum_mem fun p _ => sub_mem (X.isChart.radius_mem_lattice _) (hadm.flatChart_lat_le (hS.flatChart_isChart.radius_mem_lattice p))
  have hσg := X.mem_divisibleValueGroup_of_mem_lat hσlat
  have helat : e ∈ c.lattice := by have := add_mem hreq.1 hMlat; rwa [sub_add_cancel] at this
  have heg := X.mem_divisibleValueGroup_of_mem_lat helat
  have LAT := hLAT S.tower hS.tower_maxThick.1 hS.tower_maxThick.2.1 S.flatChart c.restrict hS.flatChart_isChart hrc hadm.flatChart_u_mem
    hadm.flatChart_lat_le hadm.flatChart_kap_le
  have hxσJ : F.valuePow (S.thickExponentDefect c) ∈ c.stageRing S.tower.numBlocks := by
    have := LAT.2.2.2.1; rwa [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
  have hxσ : F.valuePow (S.thickExponentDefect c) ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_tower_le_R_denseLevel hxσJ
  have hθa : ∀ (e' : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c) * derivationToFun (S.basisDerivation e') (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e' l => by
    have := L3.1.2.2.2 e' l
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl, add_zero] at this
    exact X.chart_R_tower_le_R_denseLevel this
  have hFF := hadm.xpow_mul_coeffDerivative_mem
  have hfR : ∀ e', F.valuePow C * S.coeff e' ∈ c.stageRing S.towerSnocDense.numBlocks := fun e' =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e', rfl⟩))

  have hg' : ∀ l, F.valuePow (C + S.thickExponentDefect c) * S.derivationOfDenseDifference zd l ∈ c.stageRing S.towerSnocDense.numBlocks := fun l => by
    have eg : S.derivationOfDenseDifference zd l = S.denseCoeff l - ∑ e' : S.FlatCoordIndex, derivationToFun (S.basisDerivation e') (zd.center l) * S.coeff e' := by
      unfold derivationOfDenseDifference; congr 1; exact Finset.sum_congr rfl fun e' _ => mul_comm _ _
    rw [eg]
    exact xpow_mul_sub_sum_mem_R X hCg hσg hxσ hθa l S.coeff
      (hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inr l, rfl⟩))) hfR
  have hBa' : ∀ l q, F.valuePow (C + S.thickExponentDefect c) * S.approxConnectionEntry zd l q ∈ c.stageRing S.towerSnocDense.numBlocks := fun l q =>
    xpow_mul_sub_sum_mem_R X hCg hσg hxσ hθa l (fun e' => S.partialDenseFn q (S.coeff e')) (hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inr l) q))
      (fun e' => hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e') q))
  have hCσlat : C + S.thickExponentDefect c ∈ c.lattice := add_mem hClat hσlat
  have hNlat : M - C - S.thickExponentDefect c ∈ c.lattice := by
    have : M - C - S.thickExponentDefect c = M - (C + S.thickExponentDefect c) := by ring
    rw [this]; exact sub_mem hMlat hCσlat
  have hNg := X.mem_divisibleValueGroup_of_mem_lat hNlat

  have hgrx : ∀ l, IsLaurentMultiple c S.towerSnocDense.numBlocks (S.derivationOfDenseDifference zd l) := fun l => ⟨_, hCσlat, hg' l⟩
  have hgLz : ∀ l, S.derivationOfDenseDifference zd l ∈ S.denseTopField := fun l => X.mem_denseTopField_of_isLaurentMultiple (hgrx l)
  have hT : ∀ l, F.valuePow (-(M - C - S.thickExponentDefect c)) *
      (S.derivationOfDenseDifference zd l - c.evalLevel S.tower.numBlocks (S.derivationOfDenseDifference zd l)) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro l
    refine X.taylor_bound_denseLevel hNlat ⟨_, hgLz l⟩ (IsLaurentMultiple.mem_Rx c hF hb (hgrx l)) fun q => ?_
    rw [(L3.2.2 q).2.2 ⟨_, hgLz l⟩]
    show F.valuePow _ * (F.valuePow (zd.radius q) * S.partialDenseFn q (S.derivationOfDenseDifference zd l)) ∈ _
    rw [L13.1 l q, hρ q, xpow_mul_xpow_mul_assoc hF (neg_mem hNg) hMg]
    exact xpow_mul_mem_of_eq hF (by ring) (hBa' l q)
  have hev : ∀ l, c.evalLevel S.tower.numBlocks (S.derivationOfDenseDifference zd l) = S.denseEval zd Cev (S.derivationOfDenseDifference zd l) := by
    intro l
    rw [X.evalLevel_eq_denseEval hCσlat (hg' l), hz]
    exact denseEval_indep_of_exponent S hF hL4p (isBaseField_L_of_isTower hF hS.tower_maxThick.1 S.tower.numBlocks) hL1.1 hzd
      (fun γ hγ => X.xpow_mem_towerTopField hγ) (add_mem hCg hσg) hCevg (add_nonneg hC0 hσ0) hCev0
      (by have := X.R_le_Az (hg' l); rw [hz] at this; exact this) (hgAz l)
  have hT' : ∀ l, F.valuePow (-(M - C - S.thickExponentDefect c)) *
      (S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) ∈ c.stageRing S.towerSnocDense.numBlocks := fun l => by rw [← hev l]; exact hT l
  have hνd : ∀ l, (e : EReal) < addVal (-(S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l))) := by
    intro l
    have h1 := le_nu_of_norm_xpow_neg_mul_le_one hF hNg (X.norm_le_one_of_mem_R le_rfl (hT' l))
    rw [nu_neg]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h1

  obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df_of_le_Ka S hS hL15 X.towerTopField_le_ka
  have hDa : ∀ l, S.derivationFn (zd.center l) = ∑ e' : S.FlatCoordIndex, S.coeff e' * derivationToFun (S.basisDerivation e') (zd.center l) := by
    intro l
    refine (L4.1 ⟨zd.center l, X.towerTopField_le_ka (hzd' l).1⟩).trans ?_
    dsimp only
    have h2 : ∀ l', S.partialDenseFn l' (zd.center l) = 0 := fun l' => (L3.2.2 l').1 ⟨_, (hzd' l).1⟩
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have h3 : derivationToFun (S.basisDerivationKillingDenseCoords zd e') (zd.center l) = derivationToFun (S.basisDerivation e') (zd.center l) :=
      ((L3.2.1 e').1 ⟨_, (hzd' l).1⟩).trans (derivationToFun_of_mem _ (hzd' l).1).symm
    rw [h3]
  have hgE : ∀ l, S.derivationOfDenseDifference zd l = S.derivationDefect l + S.extendedDerivation (S.denseBlock l - zd.center l) := by
    intro l
    have hDha : S.extendedDerivation (zd.center l) = S.derivationFn (zd.center l) := hext ⟨_, (hzd' l).1⟩
    rw [map_sub, hDha, hDa l]
    unfold derivationOfDenseDifference derivationDefect denseCoeff
    ring
  have hphiD : ((-C - η0 : ℝ) : EReal) ≤ derivationOrder S.extendedDerivation := by
    have := L6.1; rw [heta, ← EReal.coe_sub] at this; exact this
  have hDz : ∀ l, (e : EReal) < addVal (S.extendedDerivation (S.denseBlock l - zd.center l)) := by
    intro l
    by_cases h0 : S.denseBlock l - zd.center l = 0
    · rw [h0, map_zero, nu_zero]; exact EReal.coe_lt_top e
    have hza : ((M : ℝ) : EReal) < addVal (S.denseBlock l - zd.center l) := hρ l ▸ (hzd' l).2.2
    have := ereal_sub_lt_of_lt_add (addVal (S.denseBlock l - zd.center l)) (derivationOrder S.extendedDerivation) (addVal (S.extendedDerivation (S.denseBlock l - zd.center l))) M C η0
      hza hphiD (by rw [add_comm]; exact phi_add_nu_le_nu _ h0)
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by linarith)) this
  have hνev0 : addVal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) = e := by
    have hg : addVal (S.derivationOfDenseDifference zd l0) = e := by rw [hgE l0]; exact (nu_add_eq_iff_of_lt_nu _ _ e (hDz l0)).2 hl0
    have : S.denseEval zd Cev (S.derivationOfDenseDifference zd l0) =
        S.derivationOfDenseDifference zd l0 + -(S.derivationOfDenseDifference zd l0 - S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) := by ring
    rw [this]; exact (nu_add_eq_iff_of_lt_nu _ _ e (hνd l0)).2 hg

  have hT1 : ∀ l, F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l) ∈ c.stageRing S.tower.numBlocks := by
    intro l
    rcases hreq.2.2 l with h0 | ⟨hmu, hγ⟩
    · rw [h0, mul_zero]; exact zero_mem _
    · obtain ⟨-, hγlat, h1, -, -⟩ := hmu
      have hγg := X.mem_divisibleValueGroup_of_mem_lat hγlat
      have h1' : F.valuePow (-addValReal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l))) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l) ∈ c.stageRing S.tower.numBlocks := by
        rw [← TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl]; exact h1
      have := mul_mem (chart_R_mono c (Nat.zero_le _) hγ) h1'
      rw [← mul_assoc, ← xpow_add_of_mem_divisibleValueGroup hF (sub_mem hγg heg) (neg_mem hγg)] at this
      convert this using 3; ring

  have hev0ne : S.denseEval zd Cev (S.derivationOfDenseDifference zd l0) ≠ 0 := by
    intro h0; rw [h0, nu_zero] at hνev0; exact EReal.coe_ne_top e hνev0.symm
  have hvR : addValReal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) = e := by
    have := hνev0; rw [nu_eq_neg_log_norm hev0ne] at this; exact EReal.coe_injective this
  have hmu0 : c.restrict.IsMonomialTimesUnit S.tower.numBlocks (addValReal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))) (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) := by
    rcases hreq.2.2 l0 with h0 | ⟨hmu, -⟩
    · exact absurd h0 hev0ne
    · exact hmu
  rw [hvR] at hmu0
  obtain ⟨-, -, -, hu2, -⟩ := hmu0
  have hu1' : F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l0) ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_tower_le_R_denseLevel (hT1 l0)
  have hu2' : F.valuePow e * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))⁻¹ ∈ c.stageRing S.towerSnocDense.numBlocks :=
    X.chart_R_tower_le_R_denseLevel (by rw [← TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl]; exact hu2)
  have hu_norm : ‖F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)‖ = 1 := by
    have n1 := X.norm_le_one_of_mem_R le_rfl hu1'
    have n2 := X.norm_le_one_of_mem_R le_rfl hu2'
    have hprod : (F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) *
        (F.valuePow e * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))⁻¹) = 1 := by
      rw [show (F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) * (F.valuePow e * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))⁻¹) =
          (F.valuePow (-e) * F.valuePow e) * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0) * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))⁻¹) by ring,
        xpow_neg_mul_xpow hF heg, mul_inv_cancel₀ hev0ne, one_mul]
    have := congrArg norm hprod
    rw [norm_mul, norm_one] at this
    have a0 := norm_nonneg (F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))
    have b0 := norm_nonneg (F.valuePow e * (S.denseEval zd Cev (S.derivationOfDenseDifference zd l0))⁻¹)
    exact le_antisymm n1 (by nlinarith)

  have hxCell : ∀ l, F.valuePow C * S.logDerivativeOfMonomial zd l ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro l
    obtain ⟨w, hw⟩ := L4.2.2.2.1 l
    rw [hw, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have hq : ((w i : ℚ) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
      have : ((w i : ℚ) : Ω) = algebraMap k Ω ((w i : ℚ) : k) := (map_ratCast (algebraMap k Ω) (w i)).symm
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    rw [mul_left_comm]
    exact mul_mem hq (hfR _)

  have hm0 : F.valuePow (M - e - C - S.thickExponentDefect c) ∈ normLtOneInSubalgebra (c.stageRing 0) := hreq.2.1
  have hmR : F.valuePow (M - e - C - S.thickExponentDefect c) ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_zero_le_R_denseLevel hm0.1
  have hmN : ‖F.valuePow (M - e - C - S.thickExponentDefect c)‖ < 1 := hm0.2
  have hmg : M - e - C - S.thickExponentDefect c ∈ divisibleValueGroup K := sub_mem (sub_mem (sub_mem hMg heg) hCg) hσg
  have hx1 : F.valuePow (M - e) * F.valuePow (-M) = F.valuePow (-e) := by
    rw [← xpow_add_of_mem_divisibleValueGroup hF (sub_mem hMg heg) (neg_mem hMg)]; congr 1; ring
  have hx2 : F.valuePow (M - e - C - S.thickExponentDefect c) * F.valuePow (-(M - C - S.thickExponentDefect c)) = F.valuePow (-e) := by
    rw [← xpow_add_of_mem_divisibleValueGroup hF hmg (neg_mem hNg)]; congr 1; ring
  have hx3 : F.valuePow (M - e - C - S.thickExponentDefect c) * F.valuePow (S.thickExponentDefect c) * F.valuePow C = F.valuePow (M - e) := by
    rw [← xpow_add_of_mem_divisibleValueGroup hF hmg hσg, ← xpow_add_of_mem_divisibleValueGroup hF (add_mem hmg hσg) hCg]; congr 1; ring
  have hw : ∀ l, F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l) = F.valuePow (-e) * S.denseEval zd Cev (S.derivationOfDenseDifference zd l) +
      F.valuePow (M - e - C - S.thickExponentDefect c) * (F.valuePow (-(M - C - S.thickExponentDefect c)) *
        (S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) -
        F.valuePow (S.thickExponentDefect c) * (F.valuePow C * S.logDerivativeOfMonomial zd l) * S.denseCoordinate zd l) := by
    intro l
    rw [L4.2.1 l, hρ l]
    linear_combination (S.derivationOfDenseDifference zd l) * hx1 - (S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) * hx2 +
      (S.logDerivativeOfMonomial zd l * S.denseCoordinate zd l) * hx3
  have hrR : ∀ l, F.valuePow (-(M - C - S.thickExponentDefect c)) * (S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) -
      F.valuePow (S.thickExponentDefect c) * (F.valuePow C * S.logDerivativeOfMonomial zd l) * S.denseCoordinate zd l ∈ c.stageRing S.towerSnocDense.numBlocks := fun l =>
    sub_mem (hT' l) (mul_mem (mul_mem hxσ (hxCell l)) (X.denseCoordinate_mem_R hz l))
  have hwR : ∀ l, F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l) ∈ c.stageRing S.towerSnocDense.numBlocks := fun l => by
    rw [hw l]; exact add_mem (X.chart_R_tower_le_R_denseLevel (hT1 l)) (mul_mem hmR (hrR l))
  have hw0 : ‖F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l0)‖ = 1 := by
    rw [hw l0]
    have hsmall : ‖F.valuePow (M - e - C - S.thickExponentDefect c) * (F.valuePow (-(M - C - S.thickExponentDefect c)) *
        (S.derivationOfDenseDifference zd l0 - S.denseEval zd Cev (S.derivationOfDenseDifference zd l0)) -
        F.valuePow (S.thickExponentDefect c) * (F.valuePow C * S.logDerivativeOfMonomial zd l0) * S.denseCoordinate zd l0)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (X.norm_le_one_of_mem_R le_rfl (hrR l0))) hmN
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu_norm]; exact hsmall.ne'),
      hu_norm]
    exact max_eq_left hsmall.le
  have hHens : IsDominatedHenselianSubring (c.stageRing S.towerSnocDense.numBlocks) := ((X.c1L7_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart).2 S.towerSnocDense.numBlocks le_rfl).2.1

  choose θ' hθ'Lam hθ'eq using fun e' => (L3.2.1 e').2.2
  have hcfR : ∀ e', F.valuePow (M - e - C - S.thickExponentDefect c) * (F.valuePow C * S.coeff e') ∈ c.stageRing S.towerSnocDense.numBlocks :=
    fun e' => mul_mem hmR (hfR e')
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation k S.denseTopField S.denseTopField, θ =
      ∑ e', (⟨_, X.mem_denseTopField_of_mem_R (hcfR e')⟩ : S.denseTopField) • θ' e' +
      ∑ l, (⟨_, X.mem_denseTopField_of_mem_R (hwR l)⟩ : S.denseTopField) • S.partialDenseCoordinate c l := ⟨_, rfl⟩
  have hθLam : θ ∈ c.logDerivations := by
    rw [hθ]
    refine add_mem_Lam c (sum_mem_Lam c _ _ fun e' _ => smul_mem_Lam c (hcfR e') (hθ'Lam e'))
      (sum_mem_Lam c _ _ fun l _ => smul_mem_Lam c (hwR l) ((hL10 S.towerSnocDense X.towerSnocDense_isTower c X.isChart).2.1 _))
  have hval : ∀ a : S.denseTopField, ((θ a : S.denseTopField) : Ω) = F.valuePow (M - e) * S.derivationFn a := by
    intro a
    have haK : (a : Ω) ∈ algClosureInCompletion K := by rw [← hL1.2.2]; exact a.2
    rw [hθ, Derivation.add_apply, sum_derivation_apply, sum_derivation_apply, IntermediateField.coe_add,
      IntermediateField.coe_sum, IntermediateField.coe_sum]
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
    rw [L4.1 ⟨a, haK⟩]
    simp only [hθ'eq, fun l => (L3.2.2 l).2.2 a, hρ]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e' _ => ?_
      rw [← hx3]; ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      ring
  refine ⟨θ, hθLam, hval, Or.inl ⟨⟨S.denseCoordinate zd l0, X.mem_denseTopField_of_mem_R (X.denseCoordinate_mem_R hz l0)⟩,
    X.denseCoordinate_mem_R hz l0, ?_⟩, l0, hwR l0, ?_, ?_⟩
  · rw [hval]; show ¬ ‖F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l0)‖ < 1
    rw [hw0]; exact lt_irrefl 1
  · intro h0; rw [h0, norm_zero] at hw0; exact zero_ne_one hw0
  · exact hHens.1.2 _ (hwR l0) hw0

end DenseBlockData

end Foliation.Curves.Local.NormalModule

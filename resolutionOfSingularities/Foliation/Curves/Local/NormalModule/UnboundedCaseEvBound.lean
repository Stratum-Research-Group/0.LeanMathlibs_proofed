import Foliation.Curves.Local.NormalModule.UnboundedCaseEstimate

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

theorem le_nu_denseEval_g_of_le_nu_E (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hL4p : BlockRingHenselisationAndEvaluation K F)
    (C e M : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense)
    (hL3 : S.AdmissibleChartFrames C 0 zd c) (hL4 : S.DerivationDecomposition C zd) (hL6 : S.DhatGrowthBounds C zd) (hL13 : S.ApproxConnectionMatrixBounds C 0 zd c)
    (hCB : S.IsCoeffBound C) (heE : ∀ l, (e : EReal) ≤ addVal (S.derivationDefect l))
    (hMbig : ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal)) (hρ : ∀ l, zd.radius l = M)
    (hadm : S.IsAdmissibleChart C 0 zd c) {Cev : ℝ} (hCevg : Cev ∈ divisibleValueGroup K) (hCev0 : 0 ≤ Cev)
    (hgAz : ∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) :
    ∀ l, (e : EReal) ≤ addVal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) := by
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
  intro l
  have hg : (e : EReal) ≤ addVal (S.derivationOfDenseDifference zd l) := by rw [hgE l]; exact le_nu_add_of_lt_of_le _ _ e (hDz l) (heE l)
  have : S.denseEval zd Cev (S.derivationOfDenseDifference zd l) = S.derivationOfDenseDifference zd l + -(S.derivationOfDenseDifference zd l - S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) := by ring
  rw [this]; exact le_nu_add_of_lt_of_le _ _ e (hνd l) hg

end DenseBlockData

section

variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

open Classical in

noncomputable def snocChartCoeff (c0 : TowerChart F T) (d : BlockData Ω n) (p : (T.snoc z).Index) : Ω :=
  if h : ∃ p', p = T.castSuccIdx z p' then c0.center h.choose
  else if h' : ∃ t, p = T.lastIdx z t then d.center h'.choose else 0

open Classical in

noncomputable def snocChartExponent (c0 : TowerChart F T) (d : BlockData Ω n) (p : (T.snoc z).Index) : ℝ :=
  if h : ∃ p', p = T.castSuccIdx z p' then c0.radius h.choose
  else if h' : ∃ t, p = T.lastIdx z t then d.radius h'.choose else 0

noncomputable def snocChart (c0 : TowerChart F T) (d : BlockData Ω n) : TowerChart F (T.snoc z) where
  toBaseChart := c0.toBaseChart
  center := snocChartCoeff c0 d
  radius := snocChartExponent c0 d

variable (c0 : TowerChart F T) (d : BlockData Ω n)

theorem snocChartCoeff_castSuccIdx (p : T.Index) : snocChartCoeff (z := z) c0 d (T.castSuccIdx z p) = c0.center p := by
  have h : ∃ p', T.castSuccIdx z p = T.castSuccIdx z p' := ⟨p, rfl⟩
  unfold snocChartCoeff; rw [dif_pos h]
  exact congrArg c0.center (T.castSuccIdx_injective z h.choose_spec).symm

theorem snocChartExponent_castSuccIdx (p : T.Index) : snocChartExponent (z := z) c0 d (T.castSuccIdx z p) = c0.radius p := by
  have h : ∃ p', T.castSuccIdx z p = T.castSuccIdx z p' := ⟨p, rfl⟩
  unfold snocChartExponent; rw [dif_pos h]
  exact congrArg c0.radius (T.castSuccIdx_injective z h.choose_spec).symm

theorem snocChartCoeff_lastIdx (t : Fin n) : snocChartCoeff (z := z) c0 d (T.lastIdx z t) = d.center t := by
  have h : ¬ ∃ p', T.lastIdx z t = T.castSuccIdx z p' := fun ⟨p', hp'⟩ => T.castSuccIdx_ne_lastIdx z p' t hp'.symm
  have h' : ∃ t', T.lastIdx z t = T.lastIdx z t' := ⟨t, rfl⟩
  unfold snocChartCoeff; rw [dif_neg h, dif_pos h']
  exact congrArg d.center (T.lastIdx_injective z h'.choose_spec).symm

theorem snocChartExponent_lastIdx (t : Fin n) : snocChartExponent (z := z) c0 d (T.lastIdx z t) = d.radius t := by
  have h : ¬ ∃ p', T.lastIdx z t = T.castSuccIdx z p' := fun ⟨p', hp'⟩ => T.castSuccIdx_ne_lastIdx z p' t hp'.symm
  have h' : ∃ t', T.lastIdx z t = T.lastIdx z t' := ⟨t, rfl⟩
  unfold snocChartExponent; rw [dif_neg h, dif_pos h']
  exact congrArg d.radius (T.lastIdx_injective z h'.choose_spec).symm

theorem snocChart_restrict : (snocChart (z := z) c0 d).restrict = c0 := by
  obtain ⟨b, a, rho⟩ := c0
  simp only [TowerChart.restrict, snocChart]
  congr 1
  · funext p; exact snocChartCoeff_castSuccIdx ⟨b, a, rho⟩ d p
  · funext p; exact snocChartExponent_castSuccIdx ⟨b, a, rho⟩ d p

theorem snocChart_lastBlockData : (snocChart (z := z) c0 d).lastBlockData = d := by
  obtain ⟨a, rho⟩ := d
  simp only [TowerChart.lastBlockData, snocChart]
  congr 1
  · funext t; exact snocChartCoeff_lastIdx c0 ⟨a, rho⟩ t
  · funext t; exact snocChartExponent_lastIdx c0 ⟨a, rho⟩ t

end

end Foliation.Curves.Local.NormalModule

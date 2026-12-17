import Foliation.Curves.Local.NormalModule.DerivationDecomposition

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem phi_zero_eq_top : derivationOrder (0 : Derivation k Ω Ω) = ⊤ := by
  unfold derivationOrder
  refine le_antisymm le_top (le_iInf₂ fun h hh => ?_)
  rw [Derivation.zero_apply, nu_zero, nu_eq_neg_log_norm hh, EReal.top_sub_coe]

theorem le_phi_sum (hL15 : MaxThickTowerDerivationStructure K F) {ι : Type*} (s : Finset ι) (θ : ι → Derivation k Ω Ω)
    (c : EReal) (h : ∀ i ∈ s, c ≤ derivationOrder (θ i)) : c ≤ derivationOrder (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, phi_zero_eq_top]; exact le_top
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (le_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (hL15.2.2.2.2.2.2.2.1 _ _)

theorem derivationOrderOn_add_nu_le_nu_apply {L : IntermediateField k Ω} (θ : L → Ω) (h : L) (hh : h ≠ 0) :
    derivationOrderOn L θ + addVal (h : Ω) ≤ addVal (θ h) := by
  have hh' : (h : Ω) ≠ 0 := fun h0 => hh (Subtype.ext h0)
  have h1 : derivationOrderOn L θ ≤ addVal (θ h) - addVal (h : Ω) := by unfold derivationOrderOn; exact iInf₂_le h hh
  rw [nu_eq_neg_log_norm hh'] at h1 ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 h1

theorem le_derivationOrderOn_of_forall {L : IntermediateField k Ω} (θ : L → Ω) (c : EReal)
    (h : ∀ x : L, x ≠ 0 → c + addVal (x : Ω) ≤ addVal (θ x)) : c ≤ derivationOrderOn L θ := by
  unfold derivationOrderOn
  refine le_iInf₂ fun x hx => ?_
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have := h x hx
  rw [nu_eq_neg_log_norm hx'] at this ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2 this

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem f_sub_denseEval_f_mem_and_nu_ge (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hmon : BaseMonomialMembership K F) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.CoeffEvApproximation C Ca zd c := by
  intro hCB hadm
  have X : S.StandingChartFacts c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.base_isBase
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hN : S.minDenseExponent zd - C ∈ c.lattice := sub_mem hadm.minDenseExponent_mem_lat hClat
  have hNg := X.mem_divisibleValueGroup_of_mem_lat hN
  have DZ := S.dz_spec_of_chart hS hL1 hL10 hL15 hB hadm.isChart hz
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  intro e
  have hfR : F.valuePow C * S.coeff e ∈ c.stageRing S.towerSnocDense.numBlocks :=
    hadm.xpow_mul_coeffDerivative_mem _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  have hfrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.coeff e) := ⟨C, hClat, hfR⟩
  have hfLz : S.coeff e ∈ S.denseTopField := X.mem_denseTopField_of_isLaurentMultiple hfrx
  have hT := X.taylor_bound_denseLevel hN ⟨S.coeff e, hfLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hfrx) fun q => by
    rw [(DZ q).2.2 ⟨_, hfLz⟩]
    show F.valuePow _ * (F.valuePow (zd.radius q) * S.partialDenseFn q (S.coeff e)) ∈ _
    have h1 : F.valuePow C * S.partialDenseFn q (S.coeff e) ∈ c.stageRing S.towerSnocDense.numBlocks := hadm.xpow_mul_coeffDerivative_mem _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q)
    have h2 : F.valuePow (zd.radius q - S.minDenseExponent zd) ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_zero_le_R_denseLevel (hadm.xpow_exponent_sub_min_mem q)
    have := mul_mem h2 h1
    rw [xpow_mul_xpow_mul_assoc hF (sub_mem (hzd' q).2.1 (X.mem_divisibleValueGroup_of_mem_lat hadm.minDenseExponent_mem_lat)) hCg] at this
    rw [xpow_mul_xpow_mul_assoc hF (neg_mem hNg) (hzd' q).2.1]
    exact xpow_mul_mem_of_eq hF (by ring) this
  have hev : c.evalLevel S.tower.numBlocks (S.coeff e) = S.denseEval zd C (S.coeff e) := by
    rw [X.evalLevel_eq_denseEval hClat hfR, hz]
  have hT' : F.valuePow (-(S.minDenseExponent zd - C)) * (S.coeff e - S.denseEval zd C (S.coeff e)) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rw [← hev]; exact hT
  exact ⟨hT', le_nu_of_norm_xpow_neg_mul_le_one hF hNg (X.norm_le_one_of_mem_R le_rfl hT')⟩

end DenseBlockData

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem phi_extendedDerivation_lower_bounds (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hmon : BaseMonomialMembership K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hLAT : ChartLatticeComparison K F) (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DhatGrowthBounds C zd := by
  intro hCB
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hTh := hS.tower_maxThick.2.1
  have hRfc := hS.flatChart_isChart
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hflat := S.derivationFn_eq_sum_coeff_basisDerivation hS hL10 hL15 hB hLJKa
  have heta : S.flatChart.totalGap = ((∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) : ℝ) : EReal) := chart_eta_eq_sum_of_thick hTh S.flatChart
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) := ⟨_, rfl⟩
  rw [← hη0] at heta
  have hθphi : ∀ e, ((-η0 : ℝ) : EReal) ≤ derivationOrderOn S.towerTopField (fun h => ((S.basisDerivation e h : S.towerTopField) : Ω)) := by
    intro e
    have := hL14.2.1 S.tower hT hTh S.flatChart hRfc e
    rw [heta, ← EReal.coe_neg] at this; exact this
  have hfC : ∀ e, ((-C : ℝ) : EReal) ≤ addVal (S.coeff e) := fun e =>
    hCB.2.2 _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df_of_le_Ka S hS hL15 hLJKa
    have hsum : S.extendedDerivation = ∑ e : S.FlatCoordIndex, S.coeff e • S.extendedBasisDerivation e := by
      obtain ⟨θ, -, huniq⟩ := (hL15.2.2.1 S.tower hS.tower_maxThick).1 (derivationRestrictToField S.derivation hLJKa)
      have e1 := huniq S.extendedDerivation ⟨hDD, fun a => hext a⟩
      have e2 := huniq (∑ e : S.FlatCoordIndex, S.coeff e • S.extendedBasisDerivation e) ⟨Submodule.sum_mem _ fun e _ =>
        Submodule.smul_mem _ _ (extendedBasisDerivation_spec S hS hL15 e).1, fun a => by
          rw [derivationRestrict_apply, sum_derivation_apply]
          simp only [Derivation.smul_apply, smul_eq_mul, (extendedBasisDerivation_spec S hS hL15 _).2]
          rw [show derivationToFun S.derivation (a : Ω) = S.derivationFn a from rfl, hflat a]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [derivationToFun_coe]⟩
      exact e1.trans e2.symm
    rw [hsum, heta, sub_eq_add_neg, ← EReal.coe_neg]
    refine le_phi_sum hL15 _ _ _ fun e _ => ?_
    by_cases hf0 : S.coeff e = 0
    · rw [hf0, zero_smul, phi_zero_eq_top]; exact le_top
    rw [hL15.2.2.2.2.2.2.1 _ _ hf0]
    have h1 := (hL15.2.2.1 S.tower hS.tower_maxThick).2 (S.extendedBasisDerivation e) (extendedBasisDerivation_spec S hS hL15 e).1
    have h2 : (fun a : S.towerTopField => S.extendedBasisDerivation e a) = (fun a : S.towerTopField => ((S.basisDerivation e a : S.towerTopField) : Ω)) :=
      funext fun a => (extendedBasisDerivation_spec S hS hL15 e).2 a
    rw [h1, h2]
    exact add_le_add (hfC e) (hθphi e)
  ·
    rintro ⟨Ca, c, -, hadm⟩
    have L5 := S.f_sub_denseEval_f_mem_and_nu_ge hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c hCB hadm
    obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df_of_le_Ka S hS hL15 hLJKa
    rw [heta, ← EReal.coe_sub]
    refine le_derivationOrderOn_of_forall _ _ fun h hh => ?_
    have hval : S.extendedDerivation h - S.sharpDerivationFn zd C h =
        ∑ e : S.FlatCoordIndex, (S.coeff e - S.denseEval zd C (S.coeff e)) * ((S.basisDerivation e h : S.towerTopField) : Ω) := by
      rw [hext h, hflat h]
      unfold sharpDerivationFn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [derivationToFun_coe]; ring
    rw [hval]
    refine le_nu_sum _ _ _ fun e _ => ?_
    rw [nu_mul]
    have h1 := (L5 e).2
    have h2 := derivationOrderOn_add_nu_le_nu_apply (fun h => ((S.basisDerivation e h : S.towerTopField) : Ω)) h hh
    have h3 : ((-η0 : ℝ) : EReal) + addVal (h : Ω) ≤ addVal ((S.basisDerivation e h : S.towerTopField) : Ω) :=
      le_trans (add_le_add (hθphi e) le_rfl) h2
    calc (((S.minDenseExponent zd - C - η0 : ℝ) : EReal)) + addVal (h : Ω)
        = ((S.minDenseExponent zd - C : ℝ) : EReal) + (((-η0 : ℝ) : EReal) + addVal (h : Ω)) := by
          rw [← add_assoc, ← EReal.coe_add]; ring_nf
      _ ≤ addVal (S.coeff e - S.denseEval zd C (S.coeff e)) + addVal ((S.basisDerivation e h : S.towerTopField) : Ω) := add_le_add h1 h3
  ·
    intro Ca c hCa hadm
    have X : S.StandingChartFacts c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
    have L3 := S.admissibleChartFrames_of_interface hS hL1 hL10 hL14 hL15 hB hLAT hmon C Ca zd c hCB hCa hadm
    have L5 := S.f_sub_denseEval_f_mem_and_nu_ge hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c hCB hadm
    have hCg : C ∈ divisibleValueGroup K := hCB.1
    have hclat : S.minDenseExponent zd - C ∈ divisibleValueGroup K :=
      X.mem_divisibleValueGroup_of_mem_lat (sub_mem hadm.minDenseExponent_mem_lat
        (chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart X.base_isBase C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))))
    have hσg : S.thickExponentDefect c ∈ divisibleValueGroup K :=
      Submodule.sum_mem _ fun p _ => sub_mem ((chart_mem_divisibleValueGroup_of_mem_lat c X.base_isBase) (X.isChart.radius_mem_lattice _))
        ((chart_mem_divisibleValueGroup_of_mem_lat S.flatChart hRfc.isBaseChart) (hRfc.radius_mem_lattice p))
    choose Θ hΘLam hΘeq using fun e => (L3.2.1 e).2.2
    have hκR : ∀ e, F.valuePow (-(S.minDenseExponent zd - C)) * (S.coeff e - S.denseEval zd C (S.coeff e)) ∈ c.stageRing S.towerSnocDense.numBlocks :=
      fun e => (L5 e).1
    refine ⟨∑ e, (⟨_, X.mem_denseTopField_of_mem_R (hκR e)⟩ : S.denseTopField) • Θ e,
      sum_mem_Lam c _ _ fun e _ => smul_mem_Lam c (hκR e) (hΘLam e), fun a => ?_⟩
    rw [sum_derivation_apply, IntermediateField.coe_sum]
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hΘeq]
    unfold sharpDerivationDenseFn
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hx : F.valuePow (-(S.minDenseExponent zd - C - S.thickExponentDefect c)) =
        F.valuePow (-(S.minDenseExponent zd - C)) * F.valuePow (S.thickExponentDefect c) := by
      rw [← xpow_add_of_mem_divisibleValueGroup X.isMonomialFrame (neg_mem hclat) hσg]; congr 1; ring
    rw [hx]; ring

end DenseBlockData

end Foliation.Curves.Local.NormalModule

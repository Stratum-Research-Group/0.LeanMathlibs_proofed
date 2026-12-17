import Foliation.Curves.Local.NormalModule.ZetaDerivativeLinearization

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

theorem derivationFn_mem_ka (S : DenseBlockData F) (a : Ω) : S.derivationFn a ∈ algClosureInCompletion K := derivationToFun_mem _ a

theorem coeff_mem_ka (X : S.StandingChartFacts c) (e : S.FlatCoordIndex) : S.coeff e ∈ algClosureInCompletion K := by
  rcases e with i | j | p
  · show S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i ∈ algClosureInCompletion K
    exact div_mem (S.derivationFn_mem_ka _)
      (X.towerTopField_le_ka (X.xpow_mem_towerTopField (X.isStandard.flatChart_isChart.isBaseChart.exponent_mem i)))
  · exact S.derivationFn_mem_ka _
  · exact S.derivationFn_mem_ka _

theorem allCoeffs_mem_ka (X : S.StandingChartFacts c) (x : S.FlatCoordIndex ⊕ Fin S.trdeg) : S.allCoeffs x ∈ algClosureInCompletion K := by
  rcases x with e | l
  · exact coeff_mem_ka X e
  · exact S.derivationFn_mem_ka _

theorem partialDenseFn_mem_ka (S : DenseBlockData F) (q : Fin S.trdeg) (a : Ω) : S.partialDenseFn q a ∈ algClosureInCompletion K := derivationToFun_mem _ a

theorem partialDenseFn_sub_sum (X : S.StandingChartFacts c) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd)
    (hq : ∀ q : Fin S.trdeg, ∀ a : S.towerTopField, S.partialDenseFn q a = 0)
    (q i : Fin S.trdeg) {A : Ω} (B : S.FlatCoordIndex → Ω) (hA : A ∈ algClosureInCompletion K) (hB : ∀ e, B e ∈ algClosureInCompletion K) :
    S.partialDenseFn q (A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * B e) =
      S.partialDenseFn q A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.partialDenseFn q (B e) := by
  have hθ : ∀ e, derivationToFun (S.basisDerivation e) (zd.center i) ∈ algClosureInCompletion K := fun e => X.towerTopField_le_ka (derivationToFun_mem _ _)
  unfold partialDenseFn
  rw [derivationToFun_sub _ hA (sum_mem fun e _ => mul_mem (hθ e) (hB e)),
    derivationToFun_sum _ _ _ (fun e _ => mul_mem (hθ e) (hB e))]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivationToFun_mul_of_eq_zero _ (hθ e) (hB e) (hq q ⟨_, derivationToFun_mem _ _⟩)]

theorem xpow_mul_sub_sum_mem (X : S.StandingChartFacts c) {C Ca σ : ℝ} {zd : BlockData Ω S.trdeg} (hCg : C ∈ divisibleValueGroup K)
    (hσg : σ ∈ divisibleValueGroup K) (hCa : Ca = 0 ∨ Ca = C)
    (hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks) (hxσ : F.valuePow σ ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg), F.valuePow (σ + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (i : Fin S.trdeg) {A : Ω} (B : S.FlatCoordIndex → Ω) (hA : F.valuePow C * A ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hB : ∀ e, F.valuePow C * B e ∈ c.stageRing S.towerSnocDense.numBlocks) :
    F.valuePow (2 * C + σ) * (A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hCag : Ca ∈ divisibleValueGroup K := by rcases hCa with h | h <;> rw [h]; exacts [zero_mem _, hCg]
  have hxCCa : F.valuePow (C - Ca) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rcases hCa with h | h <;> rw [h]
    · rw [sub_zero]; exact hxC
    · rw [sub_self, xpow_zero_eq_one hF]; exact one_mem _
  have hxCσ : F.valuePow (C + σ) ∈ c.stageRing S.towerSnocDense.numBlocks := by rw [xpow_add_of_mem_divisibleValueGroup hF hCg hσg]; exact mul_mem hxC hxσ
  have t1 : F.valuePow (2 * C + σ) * A ∈ c.stageRing S.towerSnocDense.numBlocks :=
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF hCg (add_mem hCg hσg) hA hxCσ)
  have t2 : ∀ e, F.valuePow (2 * C + σ) * (derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF (add_mem (add_mem hσg hCag) hCg) (sub_mem hCg hCag)
      (xpow_add_mul_mul_mem hF (add_mem hσg hCag) hCg (hθa e i) (hB e)) hxCCa)
  rw [mul_sub, Finset.mul_sum]
  exact sub_mem t1 (sum_mem fun e _ => t2 e)

theorem partialDenseFn_allCoeffs_mem_coeffDerivativeSet (S : DenseBlockData F) (x : S.FlatCoordIndex ⊕ Fin S.trdeg) (q : Fin S.trdeg) : S.partialDenseFn q (S.allCoeffs x) ∈ S.coeffDerivativeSet :=
  Set.mem_union_left _ (Set.mem_union_right _ ⟨(x, q), rfl⟩)

theorem partialDenseFn_partialDenseFn_allCoeffs_mem_coeffDerivativeSet (S : DenseBlockData F) (x : S.FlatCoordIndex ⊕ Fin S.trdeg) (q q' : Fin S.trdeg) :
    S.partialDenseFn q' (S.partialDenseFn q (S.allCoeffs x)) ∈ S.coeffDerivativeSet :=
  Set.mem_union_right _ ⟨(x, q, q'), rfl⟩

theorem approxConnectionMatrixBounds_derivative_and_membership (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) (hL3 : S.AdmissibleChartFrames C Ca zd c)
    (hCB : S.IsCoeffBound C) (hCa : Ca = 0 ∨ Ca = C) (hadm : S.IsAdmissibleChart C Ca zd c) :
    (∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q) ∧
    (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
    ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
      ∀ i q, S.InXPowMulChart c (S.minDenseExponent zd - 2 * C - S.thickExponentDefect c) (S.approxConnectionEntry zd i q - S.denseEval zd Cev (S.approxConnectionEntry zd i q)) := by
  have X : S.StandingChartFacts c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.base_isBase
  have L3 := hL3 hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 X.isChart).1
  have hσlat : S.thickExponentDefect c ∈ c.lattice :=
    sum_mem fun p _ => sub_mem (X.isChart.radius_mem_lattice _) (hadm.flatChart_lat_le (hS.flatChart_isChart.radius_mem_lattice p))
  have hσg := X.mem_divisibleValueGroup_of_mem_lat hσlat
  have LAT := hLAT S.tower hS.tower_maxThick.1 hS.tower_maxThick.2.1 S.flatChart c.restrict hS.flatChart_isChart hrc hadm.flatChart_u_mem
    hadm.flatChart_lat_le hadm.flatChart_kap_le
  have hxσ : F.valuePow (S.thickExponentDefect c) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    have := LAT.2.2.2.1
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.chart_R_tower_le_R_denseLevel this
  have hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_zero_le_R_denseLevel hadm.xpow_bound_mem
  have hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e l => by
    have := L3.1.2.2.2 e l
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.chart_R_tower_le_R_denseLevel this
  have hq : ∀ q : Fin S.trdeg, ∀ a : S.towerTopField, S.partialDenseFn q a = 0 := fun q => (L3.2.2 q).1
  have hFF := hadm.xpow_mul_coeffDerivative_mem

  have h1 : ∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q := by
    intro i q
    have e : S.derivationOfDenseDifference zd i = S.denseCoeff i - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.coeff e := by
      unfold derivationOfDenseDifference; congr 1; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [e, partialDenseFn_sub_sum X hzd hq q i (A := S.denseCoeff i) S.coeff (S.derivationFn_mem_ka (S.denseBlock i)) (coeff_mem_ka X)]
    rfl

  have h3a : ∀ i q, F.valuePow (2 * C + S.thickExponentDefect c) * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks := fun i q =>
    xpow_mul_sub_sum_mem X hCg hσg hCa hxC hxσ hθa i (fun e => S.partialDenseFn q (S.coeff e))
      (hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inr i) q)) (fun e => hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q))
  have h2Clat : 2 * C + S.thickExponentDefect c ∈ c.lattice := by
    have : (2 : ℝ) * C + S.thickExponentDefect c = C + C + S.thickExponentDefect c := by ring
    rw [this]; exact add_mem (add_mem hClat hClat) hσlat
  refine ⟨h1, fun i q => by unfold InXPowMulChart; rw [neg_neg]; exact h3a i q, ?_⟩

  intro Cev hCev _ hBa i q
  have hN : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c ∈ c.lattice := by
    have : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c = S.minDenseExponent zd - (2 * C + S.thickExponentDefect c) := by ring
    rw [this]; exact sub_mem hadm.minDenseExponent_mem_lat h2Clat
  have hBrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.approxConnectionEntry zd i q) := ⟨_, h2Clat, h3a i q⟩
  have hBLz : S.approxConnectionEntry zd i q ∈ S.denseTopField := X.mem_denseTopField_of_isLaurentMultiple hBrx
  have hd : ∀ q', F.valuePow (-(S.minDenseExponent zd - 2 * C - S.thickExponentDefect c)) *
      ((S.partialDenseCoordinate c q' ⟨S.approxConnectionEntry zd i q, hBLz⟩ : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro q'
    rw [(L3.2.2 q').2.2 ⟨_, hBLz⟩]
    show F.valuePow _ * (F.valuePow (zd.radius q') * S.partialDenseFn q' (S.approxConnectionEntry zd i q)) ∈ _
    have eB : S.partialDenseFn q' (S.approxConnectionEntry zd i q) = S.partialDenseFn q' (S.partialDenseFn q (S.denseCoeff i)) -
        ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.partialDenseFn q' (S.partialDenseFn q (S.coeff e)) :=
      partialDenseFn_sub_sum X hzd hq q' i (fun e => S.partialDenseFn q (S.coeff e)) (S.partialDenseFn_mem_ka _ _) (fun e => S.partialDenseFn_mem_ka _ _)
    rw [eB]
    have hm := xpow_mul_sub_sum_mem X hCg hσg hCa hxC hxσ hθa i (fun e => S.partialDenseFn q' (S.partialDenseFn q (S.coeff e)))
      (hFF _ (partialDenseFn_partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inr i) q q')) (fun e => hFF _ (partialDenseFn_partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q q'))
    have hρd : F.valuePow (zd.radius q' - S.minDenseExponent zd) ∈ c.stageRing S.towerSnocDense.numBlocks := X.chart_R_zero_le_R_denseLevel (hadm.xpow_exponent_sub_min_mem q')
    have hρg : zd.radius q' ∈ divisibleValueGroup K := (hzd q').2.1
    have hmg : S.minDenseExponent zd ∈ divisibleValueGroup K := X.mem_divisibleValueGroup_of_mem_lat hadm.minDenseExponent_mem_lat
    have := mul_mem hρd hm
    rw [xpow_mul_xpow_mul_assoc hF (sub_mem hρg hmg) (X.mem_divisibleValueGroup_of_mem_lat h2Clat)] at this
    rw [xpow_mul_xpow_mul_assoc hF (neg_mem (X.mem_divisibleValueGroup_of_mem_lat hN)) hρg]
    exact xpow_mul_mem_of_eq hF (by ring) this
  have hT := X.taylor_bound_denseLevel hN ⟨_, hBLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hBrx) hd
  have e := X.evalLevel_eq_denseEval hCev (hBa i q)
  rw [hz] at e
  unfold InXPowMulChart
  rw [← e]
  exact hT

theorem chart_eta_eq_sum_of_thick {T : BlockTower Ω} (hTh : T.IsThick F) (c0 : TowerChart F T) :
    c0.totalGap = ((∑ p, ((T.breadthAt F p).toReal - c0.radius p) : ℝ) : EReal) := by
  classical
  have hterm : ∀ p, T.breadthAt F p - ((c0.radius p : ℝ) : EReal) = (((T.breadthAt F p).toReal - c0.radius p : ℝ) : EReal) := by
    intro p
    have htop : T.breadthAt F p ≠ ⊤ := hTh p
    have hb0 : addVal (T.elemAt p - 0) ≤ T.breadthAt F p :=
      le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) 0
    have hbot : T.breadthAt F p ≠ ⊥ := ne_bot_of_le_ne_bot (nu_ne_bot _) hb0
    rw [EReal.coe_sub, EReal.coe_toReal htop hbot]
  unfold TowerChart.totalGap
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  induction (Finset.univ : Finset T.Index) using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, ih, EReal.coe_add]

theorem phi_add_nu_le_nu (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) : derivationOrder θ + addVal h ≤ addVal (θ h) := by
  have h1 : derivationOrder θ ≤ addVal (θ h) - addVal h := by
    unfold derivationOrder; exact iInf₂_le h hh
  rw [nu_eq_neg_log_norm hh] at h1 ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 h1

theorem extendedBasisDerivation_spec (S : DenseBlockData F) (hS : S.IsStandard) (hL15 : MaxThickTowerDerivationStructure K F) (e : S.FlatCoordIndex) :
    S.extendedBasisDerivation e ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedBasisDerivation e a = ((S.basisDerivation e a : S.towerTopField) : Ω) := by
  obtain ⟨θ, hθ, -⟩ := (hL15.2.2.1 S.tower hS.tower_maxThick).1 ((Algebra.linearMap S.towerTopField Ω).compDer (S.basisDerivation e))
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = ((S.basisDerivation e a : S.towerTopField) : Ω) :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold extendedBasisDerivation
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem approxConnectionEntry_sub_connectionEntry_bound (S : DenseBlockData F) (hS : S.IsStandard) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C : ℝ) (zd : BlockData Ω S.trdeg) (hCB : S.IsCoeffBound C) (hzd : S.IsValidDenseData zd) (hc2 : 0 < S.trdeg)
    (i q : Fin S.trdeg) :
    ((S.minDenseExponent zd : ℝ) : EReal) - S.flatChart.totalGap - ((C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q) := by
  have hzd : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hTh : S.tower.IsThick F := hS.tower_maxThick.2.1
  set η0 := ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) with hη0
  have heta : S.flatChart.totalGap = ((η0 : ℝ) : EReal) := chart_eta_eq_sum_of_thick hTh S.flatChart
  have hphi : ∀ e, ((-η0 : ℝ) : EReal) ≤ derivationOrder (S.extendedBasisDerivation e) := by
    intro e
    have h1 := (hL15.2.2.1 S.tower hS.tower_maxThick).2 (S.extendedBasisDerivation e) (extendedBasisDerivation_spec S hS hL15 e).1
    have h2 := hL14.2.1 S.tower hS.tower_maxThick.1 hTh S.flatChart hS.flatChart_isChart e
    rw [h1]
    have : (fun a : S.towerTopField => S.extendedBasisDerivation e a) = (fun a : S.towerTopField => ((S.flatChart.basisDerivation e a : S.towerTopField) : Ω)) :=
      funext fun a => (extendedBasisDerivation_spec S hS hL15 e).2 a
    rw [this, EReal.coe_neg, ← heta]; exact h2
  have e1 : S.approxConnectionEntry zd i q - S.connectionEntry i q = ∑ e : S.FlatCoordIndex,
      S.extendedBasisDerivation e (S.denseBlock i - zd.center i) * S.partialDenseFn q (S.coeff e) := by
    unfold approxConnectionEntry connectionEntry
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have ha : S.extendedBasisDerivation e (zd.center i) = derivationToFun (S.basisDerivation e) (zd.center i) := by
      rw [(extendedBasisDerivation_spec S hS hL15 e).2 ⟨_, (hzd i).1⟩]; exact (derivationToFun_of_mem _ _).symm
    rw [map_sub, ha]; ring
  rw [e1]
  have hrm : S.minDenseExponent zd ≤ zd.radius i := by
    unfold minDenseExponent; rw [dif_pos hc2]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hlhs : ((S.minDenseExponent zd : ℝ) : EReal) - S.flatChart.totalGap - ((C : ℝ) : EReal) =
      ((S.minDenseExponent zd - η0 - C : ℝ) : EReal) := by
    rw [heta, ← EReal.coe_sub, ← EReal.coe_sub]
  rw [hlhs]
  apply le_nu_sum
  intro e _
  rw [nu_mul]
  by_cases h0 : S.denseBlock i - zd.center i = 0
  · rw [h0, map_zero, nu_zero, EReal.top_add_of_ne_bot (nu_ne_bot _)]; exact le_top
  have hdf : ((-C : ℝ) : EReal) ≤ addVal (S.partialDenseFn q (S.coeff e)) := hCB.2.2 _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q)
  have := ereal_sub_lt_of_lt_of_add_le (addVal (S.denseBlock i - zd.center i)) (derivationOrder (S.extendedBasisDerivation e)) (addVal (S.extendedBasisDerivation e (S.denseBlock i - zd.center i)))
    (addVal (S.partialDenseFn q (S.coeff e))) (zd.radius i) (S.minDenseExponent zd) η0 C (hzd i).2.2 (hphi e)
    (by rw [add_comm]; exact phi_add_nu_le_nu _ h0) hdf hrm
  exact this.2.le

theorem approxConnectionMatrixBounds_of_interface (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) (hL3 : S.AdmissibleChartFrames C Ca zd c) :
    S.ApproxConnectionMatrixBounds C Ca zd c := by
  intro hCB hCa hadm
  have h := approxConnectionMatrixBounds_derivative_and_membership S hS hL1 hTAY hEV hL7 hB hLAT hmon C Ca zd c hL3 hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hadm.lastBlockData_eq ▸ ((TowerChart.isChart_snoc_iff c).1 hadm.isChart).2.1
  exact ⟨h.1, fun i q => approxConnectionEntry_sub_connectionEntry_bound S hS hL14 hL15 C zd hCB hzd hL1.1.1 i q, h.2.1, h.2.2⟩

end DenseBlockData

end Foliation.Curves.Local.NormalModule

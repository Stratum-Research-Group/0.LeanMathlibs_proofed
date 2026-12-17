import Foliation.Curves.Local.NormalModule.EvaluationOnDenseBlock

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

section Dz

variable (X : S.StandingChartFacts c) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
  (hq3 : ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
    (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
    ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a)
include X hz hq3

theorem derivationToFun_partialDenseCoordinate (q : Fin S.trdeg) {a : Ω} (ha : a ∈ S.denseTopField) :
    derivationToFun (S.partialDenseCoordinate c q) a = F.valuePow (zd.radius q) * S.partialDenseFn q a := by
  rw [derivationToFun_of_mem _ ha]; exact (hq3 q).2.2 ⟨a, ha⟩

theorem derivationToFun_partialDenseCoordinate_of_mem_towerTopField (q : Fin S.trdeg) {a : Ω} (ha : a ∈ S.towerTopField) : derivationToFun (S.partialDenseCoordinate c q) a = 0 := by
  rw [derivationToFun_partialDenseCoordinate X hz hq3 q (X.towerTopField_le_denseTopField ha)]
  have : S.partialDenseFn q a = 0 := (hq3 q).1 ⟨a, ha⟩
  rw [this, mul_zero]

theorem isValidDenseData_of_lastBlockData : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1

theorem dzf_zeta (q l : Fin S.trdeg) :
    S.partialDenseFn q (S.denseCoordinate zd l) = if l = q then F.valuePow (-zd.radius l) else 0 := by
  have hzd := isValidDenseData_of_lastBlockData X hz hq3
  have hrho : zd.radius l ∈ divisibleValueGroup K := (hzd l).2.1
  have hxK : F.valuePow (-zd.radius l) ∈ algClosureInCompletion K := X.towerTopField_le_ka (X.xpow_mem_towerTopField (neg_mem hrho))
  have hzK : S.denseBlock l ∈ algClosureInCompletion K := field_le_ka (X.isStandard.denseBlock_mem_field l)
  have haK : zd.center l ∈ algClosureInCompletion K := X.towerTopField_le_ka (hzd l).1
  have e : S.denseCoordinate zd l = F.valuePow (-zd.radius l) * (S.denseBlock l - zd.center l) := by
    show (S.denseBlock l - zd.center l) / F.valuePow (zd.radius l) = _
    rw [xpow_neg_of_mem_divisibleValueGroup X.isMonomialFrame hrho, div_eq_mul_inv, mul_comm]
  have h1 : derivationToFun (S.partialDense q) (F.valuePow (-zd.radius l)) = 0 :=
    (hq3 q).1 ⟨_, X.xpow_mem_towerTopField (neg_mem hrho)⟩
  have h2 : derivationToFun (S.partialDense q) (zd.center l) = 0 := (hq3 q).1 ⟨_, (hzd l).1⟩
  have h3 : derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := (hq3 q).2.1 l
  unfold partialDenseFn
  rw [e, derivationToFun_mul _ hxK (sub_mem hzK haK), derivationToFun_sub _ hzK haK, h1, h2, h3]
  split_ifs <;> ring

theorem zeta_mem_Lz (l : Fin S.trdeg) : S.denseCoordinate zd l ∈ S.denseTopField := X.mem_denseTopField_of_mem_R (X.denseCoordinate_mem_R hz l)

theorem derivationToFun_partialDenseCoordinate_zeta (q l : Fin S.trdeg) :
    derivationToFun (S.partialDenseCoordinate c q) (S.denseCoordinate zd l) = if l = q then 1 else 0 := by
  rw [derivationToFun_partialDenseCoordinate X hz hq3 q (zeta_mem_Lz X hz hq3 l), dzf_zeta X hz hq3 q l]
  split_ifs with h
  · subst h
    have hrho : zd.radius l ∈ divisibleValueGroup K := ((isValidDenseData_of_lastBlockData X hz hq3) l).2.1
    exact xpow_mul_xpow_neg X.isMonomialFrame hrho
  · exact mul_zero _

end Dz

theorem df_zeta_sub_linearPart_mem_xpow (X : S.StandingChartFacts c) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (hq3 : ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
      (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
      ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a)
    {Cev NS N1 s0 : ℝ} (hCev : Cev ∈ c.lattice)
    (hg : ∀ i, F.valuePow Cev * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hBa : ∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks)
    (h1 : ∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q)
    (hN1 : N1 ∈ c.lattice)
    (h3 : ∀ i q, F.valuePow (-N1) * (S.approxConnectionEntry zd i q - S.denseEval zd Cev (S.approxConnectionEntry zd i q)) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hNS : NS ∈ c.lattice) (hxs0 : F.valuePow |s0| ∈ c.stageRing 0) (hs0 : s0 ∈ divisibleValueGroup K)
    (hexp : ∀ i q : Fin S.trdeg, ∃ k : ℕ, -NS + (zd.radius q - zd.radius i) = k * |s0| + -N1)
    (hH : ∀ i q : Fin S.trdeg, s0 + (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 = zd.radius q - zd.radius i)
    (hL4 : ∀ l, S.derivationFn (S.denseCoordinate zd l) = F.valuePow (-zd.radius l) * S.derivationOfDenseDifference zd l - S.logDerivativeOfMonomial zd l * S.denseCoordinate zd l)
    (i : Fin S.trdeg) :
    F.valuePow (-NS) * (S.derivationFn (S.denseCoordinate zd i) - (S.normalizedEvalDerivative zd Cev i + F.valuePow s0 *
      ∑ q, S.normalizedEvalConnection zd Cev s0 i q * S.denseCoordinate zd q - S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i)) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hb := X.base_isBase
  have hρ : ∀ l, zd.radius l ∈ c.lattice := fun l => hz ▸ X.lastBlockData_rho_mem_lat l
  have hρg : ∀ l, zd.radius l ∈ divisibleValueGroup K := fun l => X.mem_divisibleValueGroup_of_mem_lat (hρ l)
  have heB : ∀ q, S.denseEval zd Cev (S.approxConnectionEntry zd i q) = c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) := fun q => by
    rw [X.evalLevel_eq_denseEval hCev (hBa i q), hz]
  have hBrx : ∀ q, IsLaurentMultiple c S.towerSnocDense.numBlocks (S.approxConnectionEntry zd i q) := fun q => ⟨Cev, hCev, hBa i q⟩
  have hgrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.derivationOfDenseDifference zd i) := ⟨Cev, hCev, hg i⟩
  have hzR : ∀ q, S.denseCoordinate zd q ∈ c.stageRing S.towerSnocDense.numBlocks := X.denseCoordinate_mem_R hz
  have hcoef : ∀ q, IsLaurentMultiple c S.tower.numBlocks
      (F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) := fun q =>
    IsLaurentMultiple.xpow_mul c hF hb (sub_mem (hρ q) (hρ i)) (X.isLaurentMultiple_evalLevel (hBrx q))
  have hcoefLJ : ∀ q, F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) ∈ S.towerTopField :=
    fun q => X.mem_towerTopField_of_isLaurentMultiple (hcoef q)
  have hterm : ∀ q, IsLaurentMultiple c S.towerSnocDense.numBlocks
      ((F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q) := fun q =>
    IsLaurentMultiple.mul c hF hb (IsLaurentMultiple.mono c hF hb (by simp) (hcoef q))
      (IsLaurentMultiple.of_mem c hF hb (hzR q))
  have hfirst : IsLaurentMultiple c S.towerSnocDense.numBlocks (F.valuePow (-zd.radius i) * S.derivationOfDenseDifference zd i) :=
    IsLaurentMultiple.xpow_mul c hF hb (neg_mem (hρ i)) hgrx
  have hsumrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (∑ q, (F.valuePow (zd.radius q - zd.radius i) *
      c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q) :=
    IsLaurentMultiple.sum c hF hb _ _ fun q _ => hterm q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Ω, Ψ = F.valuePow (-zd.radius i) * S.derivationOfDenseDifference zd i -
      ∑ q, (F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q :=
    ⟨_, rfl⟩
  have hΨrx : IsLaurentMultiple c S.towerSnocDense.numBlocks Ψ := hΨ ▸ IsLaurentMultiple.sub c hF hb hfirst hsumrx
  have hΨLz : Ψ ∈ S.denseTopField := X.mem_denseTopField_of_isLaurentMultiple hΨrx

  have hevΨ : c.evalLevel S.tower.numBlocks Ψ = S.normalizedEvalDerivative zd Cev i := by
    rw [hΨ, X.evalLevel_sub hfirst hsumrx, X.evalLevel_sum _ _ (fun q _ => hterm q),
      X.evalLevel_xpow_mul (neg_mem (hρ i)) hgrx]
    have h0 : ∀ q, c.evalLevel S.tower.numBlocks ((F.valuePow (zd.radius q - zd.radius i) *
        c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q) = 0 := fun q => X.evalLevel_mul_denseCoordinate hz (hcoef q) q
    simp only [h0, Finset.sum_const_zero, sub_zero]
    unfold normalizedEvalDerivative
    rw [X.evalLevel_eq_denseEval hCev (hg i), hz]

  have hd : ∀ q, F.valuePow (-NS) * ((S.partialDenseCoordinate c q ⟨Ψ, hΨLz⟩ : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro q
    rw [← derivationToFun_coe]
    show F.valuePow (-NS) * derivationToFun (S.partialDenseCoordinate c q) Ψ ∈ _
    have hgLz : S.derivationOfDenseDifference zd i ∈ S.denseTopField := X.mem_denseTopField_of_isLaurentMultiple hgrx
    have hxLJ : F.valuePow (-zd.radius i) ∈ S.towerTopField := X.xpow_mem_towerTopField (neg_mem (hρg i))
    have ht : ∀ q', derivationToFun (S.partialDenseCoordinate c q) ((F.valuePow (zd.radius q' - zd.radius i) *
        c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q')) * S.denseCoordinate zd q') =
        if q' = q then F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) else 0 := by
      intro q'
      rw [derivationToFun_mul_of_eq_zero _ (X.towerTopField_le_denseTopField (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')
        (derivationToFun_partialDenseCoordinate_of_mem_towerTopField X hz hq3 q (hcoefLJ q')), derivationToFun_partialDenseCoordinate_zeta X hz hq3 q q']
      split_ifs with h
      · subst h; ring
      · ring
    have hder : derivationToFun (S.partialDenseCoordinate c q) Ψ =
        F.valuePow (zd.radius q - zd.radius i) * (S.approxConnectionEntry zd i q - c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) := by
      rw [hΨ, derivationToFun_sub _ (S.denseTopField.mul_mem (X.towerTopField_le_denseTopField hxLJ) hgLz)
          (sum_mem fun q' _ => S.denseTopField.mul_mem (X.towerTopField_le_denseTopField (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')),
        derivationToFun_mul_of_eq_zero _ (X.towerTopField_le_denseTopField hxLJ) hgLz (derivationToFun_partialDenseCoordinate_of_mem_towerTopField X hz hq3 q hxLJ),
        derivationToFun_partialDenseCoordinate X hz hq3 q hgLz, h1 i q,
        derivationToFun_sum _ _ _ (fun q' _ => S.denseTopField.mul_mem (X.towerTopField_le_denseTopField (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')),
        Finset.sum_congr rfl (fun q' _ => ht q')]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [sub_eq_add_neg (zd.radius q), xpow_add_of_mem_divisibleValueGroup hF (hρg q) (neg_mem (hρg i))]
      ring
    rw [hder, xpow_mul_xpow_mul_assoc hF (neg_mem (X.mem_divisibleValueGroup_of_mem_lat hNS)) (sub_mem (hρg q) (hρg i))]
    obtain ⟨kk, hk⟩ := hexp i q
    rw [hk, xpow_add_of_mem_divisibleValueGroup hF (natCast_mul_mem_divisibleValueGroup (abs_mem_divisibleValueGroup hs0) kk) (neg_mem (X.mem_divisibleValueGroup_of_mem_lat hN1)), mul_assoc,
      ← heB q, xpow_natCast_mul hF (abs_mem_divisibleValueGroup hs0)]
    exact mul_mem (pow_mem (X.chart_R_zero_le_R_denseLevel hxs0) kk) (h3 i q)

  have hT : F.valuePow (-NS) * (Ψ - S.normalizedEvalDerivative zd Cev i) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    have := X.taylor_bound_denseLevel hNS ⟨Ψ, hΨLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hΨrx) hd
    rw [← hevΨ]; exact this

  have hHs : F.valuePow s0 * ∑ q, S.normalizedEvalConnection zd Cev s0 i q * S.denseCoordinate zd q =
      ∑ q, (F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold normalizedEvalConnection
    have hq' : (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 ∈ divisibleValueGroup K := by
      have : (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 = (((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) - 1 : ℤ) * s0 := by
        push_cast; ring
      rw [this]; exact intCast_mul_mem_divisibleValueGroup hs0 _
    rw [heB q, ← hH i q, xpow_add_of_mem_divisibleValueGroup hF hs0 hq']
    ring
  have e : S.derivationFn (S.denseCoordinate zd i) - (S.normalizedEvalDerivative zd Cev i + F.valuePow s0 * ∑ q, S.normalizedEvalConnection zd Cev s0 i q * S.denseCoordinate zd q -
      S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i) = Ψ - S.normalizedEvalDerivative zd Cev i := by
    rw [hL4 i, hHs, hΨ]; ring
  rw [e]; exact hT

theorem rhoMin_eq_of_arithProgression (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (M s0 : ℝ)
    (hrho : ∀ i : Fin S.trdeg, zd.radius i = M + (i : ℕ) * s0) (hc2 : 0 < S.trdeg) :
    S.minDenseExponent zd = denseExponentSeqMin S.trdeg M s0 := by
  unfold minDenseExponent; rw [dif_pos hc2]
  apply le_antisymm
  · obtain ⟨l, hl, he⟩ := exists_denseExponentSeq_eq_denseExponentSeqMin S.trdeg hc2 M s0
    refine (Finset.inf'_le _ (Finset.mem_univ ⟨l, hl⟩)).trans ?_
    rw [hrho]; exact he.le
  · exact Finset.le_inf' _ _ (fun l _ => by rw [hrho]; exact denseExponentSeqMin_le_denseExponentSeq S.trdeg M s0 l l.isLt)

theorem xpow_mul_g_mem_chart (X : S.StandingChartFacts c) {C Ca σ : ℝ} {zd : BlockData Ω S.trdeg} (hCg : C ∈ divisibleValueGroup K) (hσg : σ ∈ divisibleValueGroup K)
    (hCa : Ca = 0 ∨ Ca = C) (hFF : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks) (hxσ : F.valuePow σ ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg), F.valuePow (σ + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (i : Fin S.trdeg) : F.valuePow (2 * C + σ) * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hCag : Ca ∈ divisibleValueGroup K := by rcases hCa with h | h <;> rw [h]; exacts [zero_mem _, hCg]
  have hxCCa : F.valuePow (C - Ca) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rcases hCa with h | h <;> rw [h]
    · rw [sub_zero]; exact hxC
    · rw [sub_self, xpow_zero_eq_one hF]; exact one_mem _
  have hf' : F.valuePow C * S.denseCoeff i ∈ c.stageRing S.towerSnocDense.numBlocks :=
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inr i, rfl⟩))
  have hfe : ∀ e, F.valuePow C * S.coeff e ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  have hxCσ : F.valuePow (C + σ) ∈ c.stageRing S.towerSnocDense.numBlocks := by rw [xpow_add_of_mem_divisibleValueGroup hF hCg hσg]; exact mul_mem hxC hxσ
  have t1 : F.valuePow (2 * C + σ) * S.denseCoeff i ∈ c.stageRing S.towerSnocDense.numBlocks :=
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF hCg (add_mem hCg hσg) hf' hxCσ)
  have t2 : ∀ e, F.valuePow (2 * C + σ) * (S.coeff e * derivationToFun (S.basisDerivation e) (zd.center i)) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF (add_mem hCg (add_mem hσg hCag)) (sub_mem hCg hCag)
      (xpow_add_mul_mul_mem hF hCg (add_mem hσg hCag) (hfe e) (hθa e i)) hxCCa)
  unfold derivationOfDenseDifference
  rw [mul_sub, Finset.mul_sum]
  exact sub_mem t1 (sum_mem fun e _ => t2 e)

theorem zetaDerivativeLinearForm (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C M s0 : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense)
    (hL3 : ∀ Ca, S.AdmissibleChartFrames C Ca zd c) (hL4 : S.DerivationDecomposition C zd) (hL13 : ∀ Ca, S.ApproxConnectionMatrixBounds C Ca zd c) :
    S.ZetaDerivativeLinearForm C M s0 zd c := by
  intro hCB hM hs0 hrho Ca hCa hadm hxs0 hN
  have X : S.StandingChartFacts c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.base_isBase
  have L3 := hL3 Ca hCB hCa hadm
  have L13 := hL13 Ca hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have L4 := hL4 hCB hzd
  have hc2 : 0 < S.trdeg := hL1.1.1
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
  have hρmin := rhoMin_eq_of_arithProgression S zd M s0 hrho hc2
  refine ⟨?_, ?_, L13.2.2.1, ?_⟩
  · calc ((M - 3 * C - 2 * S.trdeg * |s0| : ℝ) : EReal) - S.flatChart.totalGap
        ≤ ((M - 3 * C - 2 * S.trdeg * |s0| : ℝ) : EReal) - ((S.thickExponentDefect c : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl L3.1.2.1
      _ = ((M - 3 * C - 2 * S.trdeg * |s0| - S.thickExponentDefect c : ℝ) : EReal) := (EReal.coe_sub _ _).symm
      _ ≤ _ := by
          unfold DenseBlockData.thresholdExponent
          exact_mod_cast (by linarith [hCB.2.1])
  · intro i
    unfold InXPowMulChart
    rw [neg_neg]
    exact xpow_mul_g_mem_chart X hCg hσg hCa hadm.xpow_mul_coeffDerivative_mem hxC hxσ hθa i
  · intro Cev hCev hCev0 hg hBa
    have hevg : ∀ i, S.denseEval zd Cev (S.derivationOfDenseDifference zd i) = c.evalLevel S.tower.numBlocks (S.derivationOfDenseDifference zd i) := fun i => by
      rw [X.evalLevel_eq_denseEval hCev (hg i), hz]
    have hevB : ∀ i q, S.denseEval zd Cev (S.approxConnectionEntry zd i q) = c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) := fun i q => by
      rw [X.evalLevel_eq_denseEval hCev (hBa i q), hz]
    have hρg : ∀ l, zd.radius l ∈ divisibleValueGroup K := fun l => (hzd l).2.1
    refine ⟨fun i => ⟨?_, fun q => ?_⟩, fun i => ?_⟩
    · unfold normalizedEvalDerivative
      rw [hevg]
      exact S.towerTopField.mul_mem (X.xpow_mem_towerTopField (neg_mem (hρg i))) (X.mem_towerTopField_of_isLaurentMultiple (X.isLaurentMultiple_evalLevel ⟨Cev, hCev, hg i⟩))
    · unfold normalizedEvalConnection
      rw [hevB]
      have hq' : (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 ∈ divisibleValueGroup K := by
        have : (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 =
            (((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) - 1 : ℤ) * s0 := by push_cast; ring
        rw [this]; exact intCast_mul_mem_divisibleValueGroup hs0 _
      exact S.towerTopField.mul_mem (X.xpow_mem_towerTopField hq') (X.mem_towerTopField_of_isLaurentMultiple (X.isLaurentMultiple_evalLevel ⟨Cev, hCev, hBa i q⟩))
    · have hN1 : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c ∈ c.lattice :=
        sub_mem (sub_mem hadm.minDenseExponent_mem_lat (by
          have : (2 : ℝ) * C = C + C := by ring
          rw [this]; exact add_mem hClat hClat)) hσlat
      refine df_zeta_sub_linearPart_mem_xpow X hz L3.2.2 hCev hg hBa L13.1 hN1 (L13.2.2.2 Cev hCev hCev0 hBa) hN hxs0 hs0
        ?_ ?_ L4.2.1 i
      · intro i q
        obtain ⟨kk, -, hk⟩ := exists_nat_mul_abs_eq_expanded S.trdeg M s0 C (S.thickExponentDefect c) i q i.isLt q.isLt
        refine ⟨kk, ?_⟩
        rw [hρmin, hrho, hrho]
        unfold DenseBlockData.thresholdExponent denseExponentSeqMin
        linarith
      · intro i q
        rw [hrho, hrho]; ring

end DenseBlockData

end Foliation.Curves.Local.NormalModule

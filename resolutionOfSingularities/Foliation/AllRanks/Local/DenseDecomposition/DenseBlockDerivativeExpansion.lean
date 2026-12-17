import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockFramesAnyDerivation
import Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansionStatement

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.Derivations Curves.Local.NormalModule DenseBlockData Foliation.Statement Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

theorem derivative_zeta_expansion_of_ctx (X : DenseChartContext S c) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (hq3 : ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
      (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
      ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a)
    {Cev NS N1 : ℝ} (hCev : Cev ∈ c.lattice)
    (hg : ∀ i, F.valuePow Cev * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hBa : ∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks)
    (h1 : ∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q)
    (hN1 : N1 ∈ c.lattice)
    (h3 : ∀ i q, F.valuePow (-N1) * (S.approxConnectionEntry zd i q - S.denseEval zd Cev (S.approxConnectionEntry zd i q)) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hNS : NS ∈ c.lattice)
    (hexp : ∀ i q : Fin S.trdeg, F.valuePow (-NS + (zd.radius q - zd.radius i) + N1) ∈ c.stageRing 0)
    (hL4 : ∀ l, S.derivationFn (S.denseCoordinate zd l) = F.valuePow (-zd.radius l) * S.derivationOfDenseDifference zd l - S.logDerivativeOfMonomial zd l * S.denseCoordinate zd l)
    (i : Fin S.trdeg) :
    F.valuePow (-NS) * (S.derivationFn (S.denseCoordinate zd i) - (S.normalizedEvalDerivative zd Cev i +
      ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q - S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i)) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hb := X.isBase
  have hρ : ∀ l, zd.radius l ∈ c.lattice := fun l => hz ▸ X.lastBlockData_rho_mem_Lat l
  have hρg : ∀ l, zd.radius l ∈ divisibleValueGroup K := fun l => X.mem_divisibleValueGroup_of_mem_Lat (hρ l)
  have heB : ∀ q, S.denseEval zd Cev (S.approxConnectionEntry zd i q) = c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) := fun q => by
    rw [X.evalLevel_eq_denseEval hCev (hBa i q), hz]
  have hBrx : ∀ q, IsLaurentMultiple c S.towerSnocDense.numBlocks (S.approxConnectionEntry zd i q) := fun q => ⟨Cev, hCev, hBa i q⟩
  have hgrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.derivationOfDenseDifference zd i) := ⟨Cev, hCev, hg i⟩
  have hzR : ∀ q, S.denseCoordinate zd q ∈ c.stageRing S.towerSnocDense.numBlocks := X.zeta_mem_R hz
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
  have hΨLz : Ψ ∈ S.denseTopField := X.mem_Lz_of_isLaurentMultiple hΨrx

  have hevΨ : c.evalLevel S.tower.numBlocks Ψ = S.normalizedEvalDerivative zd Cev i := by
    rw [hΨ, X.evalLevel_sub hfirst hsumrx, X.evalLevel_sum _ _ (fun q _ => hterm q),
      X.evalLevel_xpow_mul (neg_mem (hρ i)) hgrx]
    have h0 : ∀ q, c.evalLevel S.tower.numBlocks ((F.valuePow (zd.radius q - zd.radius i) *
        c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q) = 0 := fun q => X.evalLevel_mul_zeta hz (hcoef q) q
    simp only [h0, Finset.sum_const_zero, sub_zero]
    unfold normalizedEvalDerivative
    rw [X.evalLevel_eq_denseEval hCev (hg i), hz]

  have hd : ∀ q, F.valuePow (-NS) * ((S.partialDenseCoordinate c q ⟨Ψ, hΨLz⟩ : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro q
    rw [← derivationToFun_coe]
    show F.valuePow (-NS) * derivationToFun (S.partialDenseCoordinate c q) Ψ ∈ _
    have hgLz : S.derivationOfDenseDifference zd i ∈ S.denseTopField := X.mem_Lz_of_isLaurentMultiple hgrx
    have hxLJ : F.valuePow (-zd.radius i) ∈ S.towerTopField := X.xpow_mem_towerTopField (neg_mem (hρg i))
    have ht : ∀ q', derivationToFun (S.partialDenseCoordinate c q) ((F.valuePow (zd.radius q' - zd.radius i) *
        c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q')) * S.denseCoordinate zd q') =
        if q' = q then F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) else 0 := by
      intro q'
      rw [derivationToFun_mul_of_eq_zero _ (X.towerTopField_le_Lz (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')
        (partialDenseCoordinate_eq_zero_on_towerTopField X hz hq3 q (hcoefLJ q')), partialDenseCoordinate_zeta X hz hq3 q q']
      split_ifs with h
      · subst h; ring
      · ring
    have hder : derivationToFun (S.partialDenseCoordinate c q) Ψ =
        F.valuePow (zd.radius q - zd.radius i) * (S.approxConnectionEntry zd i q - c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) := by
      rw [hΨ, derivationToFun_sub _ (S.denseTopField.mul_mem (X.towerTopField_le_Lz hxLJ) hgLz)
          (sum_mem fun q' _ => S.denseTopField.mul_mem (X.towerTopField_le_Lz (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')),
        derivationToFun_mul_of_eq_zero _ (X.towerTopField_le_Lz hxLJ) hgLz (partialDenseCoordinate_eq_zero_on_towerTopField X hz hq3 q hxLJ),
        partialDenseCoordinate_eq_xpow_mul_dzf X hz hq3 q hgLz, h1 i q,
        derivationToFun_sum _ _ _ (fun q' _ => S.denseTopField.mul_mem (X.towerTopField_le_Lz (hcoefLJ q')) (zeta_mem_Lz X hz hq3 q')),
        Finset.sum_congr rfl (fun q' _ => ht q')]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [sub_eq_add_neg (zd.radius q), xpow_add_of_mem_divisibleValueGroup hF (hρg q) (neg_mem (hρg i))]
      ring
    rw [hder, xpow_mul_xpow_mul_assoc hF (neg_mem (X.mem_divisibleValueGroup_of_mem_Lat hNS)) (sub_mem (hρg q) (hρg i))]
    have hE : -NS + (zd.radius q - zd.radius i) = (-NS + (zd.radius q - zd.radius i) + N1) + -N1 := by ring
    rw [hE, xpow_add_of_mem_divisibleValueGroup hF (add_mem (add_mem (neg_mem (X.mem_divisibleValueGroup_of_mem_Lat hNS)) (sub_mem (hρg q) (hρg i)))
        (X.mem_divisibleValueGroup_of_mem_Lat hN1)) (neg_mem (X.mem_divisibleValueGroup_of_mem_Lat hN1)), mul_assoc, ← heB q]
    exact mul_mem (X.R_zero_le_R_snoc (hexp i q)) (h3 i q)

  have hT : F.valuePow (-NS) * (Ψ - S.normalizedEvalDerivative zd Cev i) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    have := X.taylor_bound hNS ⟨Ψ, hΨLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hΨrx) hd
    rw [← hevΨ]; exact this

  have hHs : ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q =
      ∑ q, (F.valuePow (zd.radius q - zd.radius i) * c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q)) * S.denseCoordinate zd q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry
    rw [heB q]
  have e : S.derivationFn (S.denseCoordinate zd i) - (S.normalizedEvalDerivative zd Cev i + ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q -
      S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i) = Ψ - S.normalizedEvalDerivative zd Cev i := by
    rw [hL4 i, hHs, hΨ]; ring
  rw [e]; exact hT

theorem c3P5gen_of_interface (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C N : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense)
    (hL3 : ∀ Ca, S.AdmissibleChartFrames C Ca zd c) (hL4 : S.DerivationDecomposition C zd) (hL13 : ∀ Ca, S.ApproxConnectionMatrixBounds C Ca zd c) :
    Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansion S C N zd c := by
  intro hCB Ca hCa hadm hN hexp
  have X : DenseChartContext S c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.isBase
  have L3 := hL3 Ca hCB hCa hadm
  have L13 := hL13 Ca hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have L4 := hL4 hCB hzd
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 X.isChart).1
  have hσlat : S.thickExponentDefect c ∈ c.lattice :=
    sum_mem fun p _ => sub_mem (X.isChart.radius_mem_lattice _) (hadm.flatChart_lat_le (hS.Rf_isChart.radius_mem_lattice p))
  have hσg := X.mem_divisibleValueGroup_of_mem_Lat hσlat
  have LAT := hLAT S.tower hS.maxThick.1 hS.maxThick.2.1 S.flatChart c.restrict hS.Rf_isChart hrc hadm.flatChart_u_mem
    hadm.flatChart_lat_le hadm.flatChart_kap_le
  have hxσ : F.valuePow (S.thickExponentDefect c) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    have := LAT.2.2.2.1
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.R_le_R_snoc this
  have hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks := X.R_zero_le_R_snoc hadm.xpow_bound_mem
  have hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e l => by
    have := L3.1.2.2.2 e l
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.R_le_R_snoc this
  refine ⟨?_, L13.2.2.1, ?_⟩
  · intro i
    unfold InXPowMulChart
    rw [neg_neg]
    exact xpow_mul_g_mem_R X hCg hσg hCa hadm.xpow_mul_coeffDerivative_mem hxC hxσ hθa i
  · intro Cev hCev hCev0 hg hBa
    have hevg : ∀ i, S.denseEval zd Cev (S.derivationOfDenseDifference zd i) = c.evalLevel S.tower.numBlocks (S.derivationOfDenseDifference zd i) := fun i => by
      rw [X.evalLevel_eq_denseEval hCev (hg i), hz]
    have hevB : ∀ i q, S.denseEval zd Cev (S.approxConnectionEntry zd i q) = c.evalLevel S.tower.numBlocks (S.approxConnectionEntry zd i q) := fun i q => by
      rw [X.evalLevel_eq_denseEval hCev (hBa i q), hz]
    have hρ : ∀ l, zd.radius l ∈ c.lattice := fun l => hz ▸ X.lastBlockData_rho_mem_Lat l
    have hρg : ∀ l, zd.radius l ∈ divisibleValueGroup K := fun l => (hzd l).2.1
    refine ⟨fun i => ⟨?_, fun q => ?_⟩, fun i => ?_⟩
    · unfold normalizedEvalDerivative
      rw [hevg]
      exact S.towerTopField.mul_mem (X.xpow_mem_towerTopField (neg_mem (hρg i))) (X.mem_towerTopField_of_isLaurentMultiple (X.isLaurentMultiple_evalLevel ⟨Cev, hCev, hg i⟩))
    · unfold Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry
      rw [hevB]
      exact X.mem_towerTopField_of_isLaurentMultiple (IsLaurentMultiple.xpow_mul c hF hb (sub_mem (hρ q) (hρ i))
        (X.isLaurentMultiple_evalLevel ⟨Cev, hCev, hBa i q⟩))
    · have hN1 : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c ∈ c.lattice :=
        sub_mem (sub_mem hadm.minDenseExponent_mem_lat (by
          have : (2 : ℝ) * C = C + C := by ring
          rw [this]; exact add_mem hClat hClat)) hσlat
      unfold InXPowMulChart
      refine derivative_zeta_expansion_of_ctx X hz L3.2.2 hCev hg hBa L13.1 hN1 (L13.2.2.2 Cev hCev hCev0 hBa) hN
        (fun i q => ?_) L4.2.1 i
      have e : -N + (zd.radius q - zd.radius i) + (S.minDenseExponent zd - 2 * C - S.thickExponentDefect c) =
          zd.radius q - zd.radius i + S.minDenseExponent zd - 2 * C - S.thickExponentDefect c - N := by ring
      rw [e]; exact hexp i q

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

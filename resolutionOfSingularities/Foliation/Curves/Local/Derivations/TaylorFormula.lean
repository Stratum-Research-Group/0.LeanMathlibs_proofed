import Foliation.Curves.Local.Derivations.TaylorMapEvaluationAtZero

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

open Classical

variable {c : TowerChart F T}

noncomputable def xMonomialExp (a : Fin F.valueRank → ℕ) : RegularParameterIndex F T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim a 0)

@[simp] theorem xMonomialExp_inl (a : Fin F.valueRank → ℕ) (i : Fin F.valueRank) : xMonomialExp (T := T) a (Sum.inl i) = a i := by
  simp [xMonomialExp]

@[simp] theorem xMonomialExp_inr (a : Fin F.valueRank → ℕ) (p : T.Index) : xMonomialExp (T := T) a (Sum.inr p) = 0 := by
  simp [xMonomialExp]

theorem polyEvalInChartRing_xMonomialExp (H : c.PowerSeriesEmbeddingHypotheses) (a : Fin F.valueRank → ℕ) :
    ((polyEvalInChartRing H (MvPolynomial.monomial (xMonomialExp a) 1) : c.stageRing T.numBlocks) : Ω) = ∏ i, c.monomial i ^ a i := by
  simp only [polyEvalInChartRing, MvPolynomial.aeval_monomial, map_one, _root_.one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [xMonomialExp_inr, pow_zero, Finset.prod_const_one, _root_.mul_one, xMonomialExp_inl]
  rfl

theorem coeff_iota_mul_sub_evalFromHom_eq_zero (H : c.TaylorExpansionHypotheses) {j : ℕ} (hj : j < T.numBlocks) (w : T.Index → c.stageRing T.numBlocks)
    (a b : Fin F.valueRank → ℕ) (G : c.stageRing T.numBlocks)
    (hder : ∀ p : T.Index, j ≤ p.1.val →
      polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial (xMonomialExp a) 1) * towerParamPartialDeriv H.toTaylorMapWithBasisDerivations p G =
        polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial (xMonomialExp b) 1) * w p) :
    ∀ m, ¬ xMonomialExp b ≤ m → coeff m (chartRingToPowerSeries H.toIotaHyp
      (polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial (xMonomialExp a) 1) * (G - evalFromHom H hj.le G))) = 0 := by
  intro m hbm
  haveI := H.isStandardFramedSetup.1.1
  haveI : CharZero c.residueField := charZero_of_injective_algebraMap (algebraMap k c.residueField).injective
  rw [map_mul, chartRingToPowerSeries_polyEvalInChartRing, MvPolynomial.coe_monomial, coeff_monomial_mul]
  split_ifs with ham
  swap; · rfl
  rw [_root_.one_mul, map_sub, map_sub, coeff_iota_evalFromHom H hj.le]
  split_ifs with hu
  · exact sub_self _
  rw [sub_zero]
  simp only [MonomialFreeOfBlocksFrom, not_forall] at hu
  obtain ⟨p, hp, hne⟩ := hu
  set m' := m - xMonomialExp a with hm'
  have hmp : m (Sum.inr p) = m' (Sum.inr p) := by simp [hm']
  set μ := m - Finsupp.single (Sum.inr p) 1 with hμ
  have hμe : ∀ e, μ e = m e - if e = Sum.inr p then 1 else 0 := by
    intro e; simp [hμ, Finsupp.single_apply, eq_comm]
  have haμ : xMonomialExp a ≤ μ := by
    intro e
    rw [hμe]
    rcases e with i | q
    · simp only [reduceCtorEq, if_false, Nat.sub_zero]; exact ham (Sum.inl i)
    · simp
  have hbμ : ¬ xMonomialExp b ≤ μ := by
    intro h; apply hbm; intro e
    rcases e with i | q
    · have := h (Sum.inl i); rw [hμe] at this; simpa using this
    · simp
  have hkey0 := congrArg (chartRingToPowerSeries H.toIotaHyp) (hder p hp)
  rw [map_mul, map_mul, chartRingToPowerSeries_polyEvalInChartRing, chartRingToPowerSeries_polyEvalInChartRing, iota_towerParamPartialDeriv, MvPolynomial.coe_monomial,
    MvPolynomial.coe_monomial] at hkey0
  have hkey := congrArg (coeff μ) hkey0
  rw [coeff_monomial_mul, coeff_monomial_mul, if_pos haμ, if_neg hbμ, _root_.one_mul,
    coeff_pderiv] at hkey
  have hidx : μ - xMonomialExp a + Finsupp.single (Sum.inr p) 1 = m' := by
    ext e
    have h1 := hμe e
    have h2 := ham e
    simp only [hm', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply] at h1 h2 ⊢
    rcases e with i | q
    · simp only [reduceCtorEq, if_false] at h1 ⊢; omega
    · by_cases hq : Sum.inr p = (Sum.inr q : RegularParameterIndex F T)
      · rw [if_pos hq]; rw [if_pos hq.symm] at h1; simp only [xMonomialExp_inr] at h1 ⊢
        have : 1 ≤ m (Sum.inr q) := by
          cases hq; rw [hmp]; exact Nat.one_le_iff_ne_zero.mpr hne
        omega
      · rw [if_neg hq]; rw [if_neg (Ne.symm hq)] at h1; simp only [xMonomialExp_inr] at h1 ⊢; omega
  have hcount : (((μ - xMonomialExp a : RegularParameterIndex F T →₀ ℕ) (Sum.inr p) : ℕ) : c.residueField) + 1 =
      ((m' (Sum.inr p) : ℕ) : c.residueField) := by
    have : (μ - xMonomialExp a : RegularParameterIndex F T →₀ ℕ) (Sum.inr p) + 1 = m' (Sum.inr p) := by
      have := congrArg (fun f : RegularParameterIndex F T →₀ ℕ => f (Sum.inr p)) hidx
      simpa using this
    exact_mod_cast this
  rw [hidx, hcount] at hkey
  exact (mul_eq_zero.mp hkey).resolve_right (Nat.cast_ne_zero.mpr hne)

theorem Du_monomialProd_pow (H : c.PowerSeriesEmbeddingDerivationHypotheses) (p : T.Index) (n : ℕ) : towerParamPartialDerivFun c p (c.monomialProd ^ n) = 0 := by
  have e : c.monomialProd ^ n =
      MvPolynomial.aeval c.coords (MvPolynomial.monomial (xMonomialExp (T := T) fun _ => n) (1 : c.residueField)) := by
    rw [monomialProd, ← Finset.prod_pow]
    exact (polyEvalInChartRing_xMonomialExp H.toPowerSeriesEmbeddingHypotheses (fun _ => n)).symm
  rw [e, towerParamPartialDerivFun_aeval H p, MvPolynomial.pderiv_monomial, xMonomialExp_inr, Nat.cast_zero, MulZeroClass.mul_zero,
    MvPolynomial.monomial_zero, map_zero]

end TowerChart

open TowerChart in

theorem chartTaylorEstimate (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F)
    (hL10 : ChartDerivationLatticeBasis K F) : ChartTaylorEstimate K F := by
  classical
  intro T hT c hc j hj N hN h hRx hder
  have H : c.TaylorExpansionHypotheses := ⟨hs, hL1, hL5, hL7, hL10, hT, hc⟩
  have hF := hs.2
  have hb := hc.isBaseChart
  have P := H.toEvHyp.evalFromProperties j hj.le
  have hne : c.monomialProd ≠ 0 := c.monomialProd_ne_zero hF hb
  obtain ⟨n, hn⟩ := hRx
  have hev := P.monomialProd_pow_linear n (h : Ω) hn
  refine ⟨⟨n, ?_⟩, ?_⟩
  · rw [hev, ← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), _root_.one_mul]; exact P.map_mem _ hn
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat hF hb hN
  set a : Fin F.valueRank → ℕ := fun i => (-(e i + n)).toNat with ha
  set b : Fin F.valueRank → ℕ := fun i => (e i + n).toNat with hb'
  have hab : ∀ i, e i + (n : ℤ) + (a i : ℤ) = (b i : ℤ) := fun i => by
    simp only [ha, hb']; omega
  have hxpne : ∀ i, c.monomial i ≠ 0 := c.xp_ne_zero hF hb
  have hkeyΩ : F.valuePow N * c.monomialProd ^ n * ∏ i, c.monomial i ^ a i = ∏ i, c.monomial i ^ b i := by
    rw [he, TowerChart.monomialProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hxpne i),
      ← zpow_add₀ (hxpne i), hab i]
  have hpa : ∏ i, c.monomial i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hxpne i)
  have hNC : N ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hN
  have hxN : F.valuePow N ≠ 0 := hF.valuePow_ne_zero N hNC
  let G : c.stageRing T.numBlocks := ⟨c.monomialProd ^ n * h, hn⟩
  let w : T.Index → c.stageRing T.numBlocks := fun p => if hp : j ≤ p.1.val then
    ⟨F.valuePow (-N) * ((c.basisDerivation (.inr (.inr p)) h : T.stageField F T.numBlocks) : Ω), hder p hp⟩ else 0
  have hderG : ∀ p : T.Index, j ≤ p.1.val →
      TowerChart.polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial (TowerChart.xMonomialExp a) 1) * TowerChart.towerParamPartialDeriv H.toTaylorMapWithBasisDerivations p G =
        TowerChart.polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial (TowerChart.xMonomialExp b) 1) * w p := by
    intro p hp
    apply Subtype.ext
    have hDG : ((TowerChart.towerParamPartialDeriv H.toTaylorMapWithBasisDerivations p G : c.stageRing T.numBlocks) : Ω) =
        c.monomialProd ^ n * ((c.basisDerivation (.inr (.inr p)) h : T.stageField F T.numBlocks) : Ω) := by
      show TowerChart.towerParamPartialDerivFun c p (c.monomialProd ^ n * h) = _
      rw [TowerChart.towerParamPartialDerivFun_mul H.toTaylorMapWithBasisDerivations p (Subalgebra.pow_mem _ (TowerChart.R_top_subset_L_top H.toIotaHyp (c.monomialProd_mem_R _)) _) h.2,
        TowerChart.Du_monomialProd_pow H.toTaylorMapWithBasisDerivations p n, MulZeroClass.mul_zero, add_zero, TowerChart.towerParamPartialDerivFun, TowerChart.derivationToFun_of_mem _ h.2]
    simp only [Subalgebra.coe_mul, TowerChart.polyEvalInChartRing_xMonomialExp, hDG, w, dif_pos hp]
    rw [← hkeyΩ, xpow_neg hF hNC]
    field_simp
  have hspan := TowerChart.mem_span_polyEvalInChartRing_monomial_of_iota_coeff_eq_zero H.toIotaHyp (TowerChart.xMonomialExp b) (TowerChart.coeff_iota_mul_sub_evalFromHom_eq_zero H hj w a b G hderG)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hspan
  have hr' := congrArg (fun x : c.stageRing T.numBlocks => (x : Ω)) hr
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, TowerChart.polyEvalInChartRing_xMonomialExp, TowerChart.evalFromHom_apply] at hr'
  have hevG : c.evalFrom j (c.monomialProd ^ n * (h : Ω)) = c.monomialProd ^ n * c.evalFrom j h := by
    rw [hev, ← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), _root_.one_mul]
  rw [show ((G : c.stageRing T.numBlocks) : Ω) = c.monomialProd ^ n * h from rfl, hevG] at hr'
  have : F.valuePow (-N) * ((h : Ω) - c.evalFrom j h) = r := by
    rw [xpow_neg hF hNC]
    have h2 : (∏ i, c.monomial i ^ a i) * (c.monomialProd ^ n * (h : Ω) - c.monomialProd ^ n * c.evalFrom j h) =
        (∏ i, c.monomial i ^ b i) * r := by rw [← hr']; ring
    rw [← hkeyΩ] at h2
    have hxp : c.monomialProd ^ n ≠ 0 := pow_ne_zero _ hne
    have h3 : (h : Ω) - c.evalFrom j h = F.valuePow N * r := by
      apply mul_left_cancel₀ (mul_ne_zero hpa hxp)
      linear_combination h2
    rw [h3, ← _root_.mul_assoc, inv_mul_cancel₀ hxN, _root_.one_mul]
  rw [this]; exact r.2

end Foliation.Curves.Local.Derivations

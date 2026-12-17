import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.SecondPointSymmetry
import LargeCharacteristic.LimitLemma.SecondPointLinear
import LargeCharacteristic.LimitLemma.SecondPointChoice

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem secondPoint_infinite (k : Type*) [Field k] [IsSepClosed k] : Infinite k := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : Fintype k := Fintype.ofFinite k
  set q := Fintype.card k with hqdef
  let f : Polynomial k := Polynomial.X ^ q - Polynomial.X + 1
  have hcast : (q : k) = 0 := FiniteField.cast_card_eq_zero k
  have hder : Polynomial.derivative f = -1 := by
    simp only [f, map_add, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, hcast, map_zero, zero_mul, zero_sub, add_zero]
  have hsep : f.Separable := by
    unfold Polynomial.Separable
    rw [hder]
    exact isCoprime_one_right.neg_right
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have := Polynomial.eq_C_of_degree_eq_zero h0
    have h1 : Polynomial.derivative f = 0 := by rw [this, Polynomial.derivative_C]
    rw [hder] at h1
    exact one_ne_zero (neg_eq_zero.1 h1)
  obtain ⟨a, ha⟩ := IsSepClosed.exists_root f hdeg hsep
  have hpow : a ^ q = a := FiniteField.pow_card a
  simp only [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hpow, sub_self, zero_add] at ha
  exact one_ne_zero ha

theorem secondPoint_exists_of_bind₁_ne_zero {σ R : Type*} [CommRing R]
    (f : σ → MvPolynomial σ R) (T : Set σ) (hf : ∀ t ∈ T, f t = 0) (q : MvPolynomial σ R)
    (hq : MvPolynomial.bind₁ f q ≠ 0) :
    ∃ e, MvPolynomial.coeff e q ≠ 0 ∧ ∀ t ∈ T, e t = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hq
  rw [q.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨t, htT, het⟩ := hcon e (MvPolynomial.mem_support_iff.1 he)
  rw [MvPolynomial.bind₁_monomial]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 het) ?_)
  rw [hf t htT, zero_pow het]

theorem secondPoint_bind₁_eq_self {σ R : Type*} [CommRing R]
    (f : σ → MvPolynomial σ R) (T : Set σ) (hf : ∀ t, t ∉ T → f t = MvPolynomial.X t)
    (q : MvPolynomial σ R) (hq : ∀ e, MvPolynomial.coeff e q ≠ 0 → ∀ t ∈ T, e t = 0) :
    MvPolynomial.bind₁ f q = q := by
  classical
  have h1 : MvPolynomial.bind₁ f q = ∑ e ∈ q.support,
      MvPolynomial.bind₁ f (MvPolynomial.monomial e (MvPolynomial.coeff e q)) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
  rw [h1]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [MvPolynomial.bind₁_monomial, MvPolynomial.monomial_eq, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [hf t fun htT => (Finsupp.mem_support_iff.1 ht) (hq e (MvPolynomial.mem_support_iff.1 he) t htT)]

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

theorem secondPoint_om1_pos (heta : 0 < P.eta) (sc : P.ScaleData) (s : Fin (n + 2)) :
    0 < P.om1 sc.Z1 sc.Xs s := by
  by_cases hl : P.IsLow sc.Z1 s
  · have := P.scale_om1_ge_low heta sc hl
    have := P.scale_bExt_nonneg s
    have := P.scale_Z1_pos heta sc
    linarith
  · rw [P.scale_om1_not_low hl]
    have hX := sc.Xs_le_delta
    have hR : 0 < S.maxWeight := by
      have : P.eta = S.maxWeight - P.be1 := rfl
      linarith [P.be1_nonneg]
    unfold gaugeDelta at hX
    linarith

theorem secondPoint_exponentWeight_eq_zero (heta : 0 < P.eta) (sc : P.ScaleData)
    {e : Fin (n + 2) →₀ ℕ} (he : exponentWeight (P.om1 sc.Z1 sc.Xs) e = 0) : e = 0 := by
  ext t
  by_contra ht
  have h1 : (e t : ℝ) * P.om1 sc.Z1 sc.Xs t ≤ exponentWeight (P.om1 sc.Z1 sc.Xs) e :=
    Finset.single_le_sum (f := fun j => (e j : ℝ) * P.om1 sc.Z1 sc.Xs j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (P.secondPoint_om1_pos heta sc j).le)
      (Finset.mem_univ t)
  have h2 : (0 : ℝ) < e t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have h3 := P.secondPoint_om1_pos heta sc t
  rw [he] at h1
  have := mul_pos h2 h3
  simp only [Finsupp.coe_zero, Pi.zero_apply] at ht
  linarith

open Classical in

theorem secondPoint_blDeg_eq (sc : P.ScaleData) {e e' : Fin (n + 2) →₀ ℕ}
    (h : exponentWeight (P.om1 sc.Z1 sc.Xs) e = exponentWeight (P.om1 sc.Z1 sc.Xs) e') :
    (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e' i := by
  by_contra hne
  rw [P.scale_weight_split sc e, P.scale_weight_split sc e'] at h
  set Je := (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) with hJedef
  set J0 := (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e' i) with hJ0def
  have hD : ((Je : ℝ) - J0) ≠ 0 := by
    intro h0
    apply hne
    exact_mod_cast (sub_eq_zero.1 h0)
  apply sc.not_mem_span
  have hmem : ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i),
      ((((e' i : ℚ) - e i) / ((Je : ℚ) - J0) : ℚ) : ℝ) * P.om1 sc.Z1 sc.Xs i ∈
      Submodule.span ℚ ((fun l => P.om1 sc.Z1 sc.Xs l) '' {l | P.IsLow sc.Z1 l}) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)
  convert hmem using 1
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i),
      ((((e' i : ℚ) - e i) / ((Je : ℚ) - J0) : ℚ) : ℝ) * P.om1 sc.Z1 sc.Xs i =
      (∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), (e' i : ℝ) * P.om1 sc.Z1 sc.Xs i -
        ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), (e i : ℝ) * P.om1 sc.Z1 sc.Xs i) /
        ((Je : ℝ) - J0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  rw [e1, eq_div_iff hD]
  linarith

open Classical in

theorem secondPoint_exp_of_weight_top (heta : 0 < P.eta) (sc : P.ScaleData)
    {e : Fin (n + 2) →₀ ℕ}
    (he : exponentWeight (P.om1 sc.Z1 sc.Xs) e = S.maxWeight - sc.Xs) :
    ∃ l, ¬ P.IsLow sc.Z1 l ∧ e = Finsupp.single l 1 := by
  by_cases hB : ∃ l, e l ≠ 0 ∧ ¬ P.IsLow sc.Z1 l
  · obtain ⟨l, hl, hll⟩ := hB
    refine ⟨l, hll, ?_⟩
    have hle : Finsupp.single l 1 ≤ e := by
      intro t
      by_cases ht : t = l
      · subst ht
        simp only [Finsupp.single_eq_same]
        omega
      · simp [Ne.symm ht]
    obtain ⟨e', rfl⟩ : ∃ e', e = Finsupp.single l 1 + e' :=
      ⟨e - Finsupp.single l 1, (add_tsub_cancel_of_le hle).symm⟩
    rw [exponentWeight_add, exponentWeight_single, P.scale_om1_not_low hll] at he
    have h0 : exponentWeight (P.om1 sc.Z1 sc.Xs) e' = 0 := by linarith
    rw [P.secondPoint_exponentWeight_eq_zero heta sc h0, add_zero]
  · push Not at hB
    exfalso
    rw [P.scale_weight_split sc e] at he
    have hJ0 : (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        by_contra h
        exact (Finset.mem_filter.1 hi).2 (hB i h)
    rw [hJ0, Nat.cast_zero, zero_mul, zero_add] at he
    apply sc.not_mem_span
    rw [← he]
    refine Submodule.sum_mem _ fun i hi => ?_
    have e1 : (e i : ℝ) * P.om1 sc.Z1 sc.Xs i = ((e i : ℚ)) • P.om1 sc.Z1 sc.Xs i := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)

theorem secondPoint_exp_avoid (sc : P.ScaleData) {s : Fin (n + 2)} (hs : P.IsLow sc.Z1 s)
    {e : Fin (n + 2) →₀ ℕ} (he : exponentWeight (P.om1 sc.Z1 sc.Xs) e = P.om1 sc.Z1 sc.Xs s)
    (t : Fin (n + 2)) (ht : ¬ P.IsLow sc.Z1 t) : e t = 0 := by
  by_contra h
  have h1 : (e t : ℝ) * P.om1 sc.Z1 sc.Xs t ≤ exponentWeight (P.om1 sc.Z1 sc.Xs) e :=
    Finset.single_le_sum (f := fun j => (e j : ℝ) * P.om1 sc.Z1 sc.Xs j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (sc.om1_nonneg j)) (Finset.mem_univ t)
  have h2 : (1 : ℝ) ≤ e t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have h3 := sc.om1_low_lt s hs
  have h4 := P.scale_om1_not_low (Xs := sc.Xs) ht
  have h5 : 0 ≤ P.om1 sc.Z1 sc.Xs t := sc.om1_nonneg t
  rw [h4] at h1 h5
  nlinarith

end ProjectedData

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}

theorem conditionBPrime_of_not_dominates [Fact p.Prime] (hG : ConditionG (n + 2) g.c p)
    {S₀ : Setting.{u} p (n + 2)} (D₀ : S₀.GenericChangeData S) (hw₀ : ∀ i, 0 < S₀.centre.w i)
    (P : ProjectedData g S) (heta : 0 < P.eta) {sc : P.ScaleData} (pr : P.ScalePair sc)
    (h : ¬ S.Dominates pr.V1) : pr.ConditionBPrime := by
  classical
  have hw : ∀ i, 0 < S.centre.w i :=
    Setting.BaseChange.weights_pos ⟨D₀.toBaseChangeData⟩ hw₀

  obtain ⟨Q0, φ, J, hφ, hlt, hle, hJ1, -⟩ := P.exists_series_of_not_dominates hw hG heta pr h
  have hωpos : ∀ s, 0 < pr.V1.w s := P.secondPoint_om1_pos heta sc
  have hφ0 : ∀ t, φ (pr.V0.Y t) = X t := hφ
  have hQ0 : φ Q0 ≠ 0 := by
    intro h0
    have hQ : Q0 = 0 := φ.injective (by rw [h0, map_zero])
    rw [hQ, Centre.value_zero] at hlt
    exact not_top_lt hlt
  obtain ⟨e0, he0, hmin⟩ := WeightedInitialForm.exists_min pr.V1.nonneg hQ0
  set w0 := exponentWeight pr.V1.w e0 with hw0def
  have hval0 : pr.V1.value Q0 = ENNReal.ofReal w0 := by
    rw [pr.V1.value_eq_iInf hφ]
    exact WeightedInitialForm.weightInf_eq he0 hmin
  have hQ0mem : Q0 ∈ pr.V1.ideal w0 := (pr.V1.mem_ideal_iff hφ _ _).2 fun e he => hmin e he
  set F := WeightPart.weightPart pr.V1.w w0 (φ Q0) with hFdef
  have hF : F ≠ 0 := by
    intro h0
    have := WeightPart.coeff_weightPart hωpos w0 (φ Q0) e0
    rw [← hFdef, h0, MvPolynomial.coeff_zero_apply, if_pos rfl] at this
    exact he0 this.symm

  set B : Finset (Fin (n + 2)) := Finset.univ.filter (fun s => ¬ P.IsLow sc.Z1 s) with hBdef
  set Λ : Matrix (Fin (n + 2)) (Fin (n + 2)) S.k :=
    Matrix.of fun s t => linearPart (pr.V1.Y s) t with hΛdef
  have hΛ : IsUnit Λ.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    exact pr.V1.isParameters.linearIndependent
  set y : Fin (n + 2) → S.k := Matrix.mulVec D₀.gg⁻¹ (Pi.single 0 1) with hydef
  have hy : y ≠ 0 := by
    intro h0
    have h1 : Matrix.mulVec D₀.gg y = Pi.single 0 1 := by
      rw [hydef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ D₀.gg_det, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 0
    simp at h2
  have hinf : Infinite S₀.k := secondPoint_infinite S₀.k
  have hA : IsUnit (Λ * D₀.gg).det := by
    rw [Matrix.det_mul]
    exact hΛ.mul D₀.gg_det
  obtain ⟨u, hu, hρu⟩ := SecondPointChoice.exists_subst_ne_zero D₀.j B (Λ * D₀.gg) hA y hy F hF

  set c := u⁻¹ with hcdef
  have hc : IsUnit c.det := by
    rw [hcdef]
    exact (Matrix.isUnit_nonsing_inv_det_iff).2 hu
  obtain ⟨io, hioj, hiogg⟩ := SecondPointField.exists_ringEquiv D₀ c hc
  have hioj' : ∀ b, io.symm (D₀.j b) = D₀.j b := fun b => by
    rw [RingEquiv.symm_apply_eq, hioj]
  have hiogg' : ∀ i l, io.symm (D₀.gg i l) = (D₀.gg * u.map D₀.j) i l := by
    intro i l
    rw [RingEquiv.symm_apply_eq]
    have h1 : io ((D₀.gg * u.map D₀.j) i l) = ((D₀.gg * c.map D₀.j) * u.map D₀.j) i l := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, hioj]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hiogg, Matrix.mul_apply]
      simp only [Matrix.map_apply]
    rw [h1, Matrix.mul_assoc, ← Matrix.map_mul, hcdef, Matrix.nonsing_inv_mul _ hu,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  set τ := secondPointSymmetry_tau D₀ io with hτdef
  set τ' := secondPointSymmetry_tau D₀ io.symm with hτ'def
  have hτF := secondPointSymmetry_tau_Fbar D₀ io hioj
  have hτ'F := secondPointSymmetry_tau_Fbar D₀ io.symm hioj'
  have hτC := secondPointSymmetry_tau_C D₀ io
  have hτ'C := secondPointSymmetry_tau_C D₀ io.symm
  have hτ'X := secondPointSymmetry_tau_X D₀ io.symm (u.map D₀.j) hiogg'
  have hττ' : ∀ x, τ (τ' x) = x := secondPointSymmetry_tau_symm D₀ io
  have hτV1 : ∀ s, τ (pr.V1.Y s) ∈ pr.V1.ideal (pr.V1.w s) :=
    P.secondPointSymmetry_map_V1 hw heta pr τ hτF
  have hτ'V1 : ∀ s, τ' (pr.V1.Y s) ∈ pr.V1.ideal (pr.V1.w s) :=
    P.secondPointSymmetry_map_V1 hw heta pr τ' hτ'F

  set L' : Fin (n + 2) → MvPolynomial (Fin (n + 2)) S.k :=
    fun s => WeightPart.weightPart pr.V1.w (pr.V1.w s) (φ (τ' (pr.V1.Y s))) with hL'def
  set L : Fin (n + 2) → MvPolynomial (Fin (n + 2)) S.k :=
    fun s => WeightPart.weightPart pr.V1.w (pr.V1.w s) (φ (τ (pr.V1.Y s))) with hLdef
  have hTRQ : WeightPart.weightPart pr.V1.w w0 (φ (τ' Q0)) =
      MvPolynomial.bind₁ L' (MvPolynomial.map (io.symm : S.k →+* S.k) F) := by
    have h1 := WeightPart.weightPart_map hωpos hφ τ'.toRingHom (io.symm : S.k →+* S.k)
      (fun c => hτ'C c) (fun t => hτ'V1 t) hQ0mem
    exact h1
  have hLL' : ∀ s, MvPolynomial.bind₁ L (MvPolynomial.map (io : S.k →+* S.k) (L' s)) =
      MvPolynomial.X s := by
    intro s
    have h1 := WeightPart.weightPart_map hωpos hφ τ.toRingHom (io : S.k →+* S.k)
      (fun c => hτC c) (fun t => hτV1 t) (hτ'V1 s)
    have h2 : WeightPart.weightPart pr.V1.w (pr.V1.w s) (φ (τ (τ' (pr.V1.Y s)))) =
        MvPolynomial.bind₁ L (MvPolynomial.map (io : S.k →+* S.k) (L' s)) := h1
    rw [hττ', hφ, WeightPart.weightPart_X hωpos] at h2
    exact h2.symm
  have hinj : Function.Injective (MvPolynomial.bind₁ L') := by
    let Φ : MvPolynomial (Fin (n + 2)) S.k →+* MvPolynomial (Fin (n + 2)) S.k :=
      (MvPolynomial.bind₁ L).toRingHom.comp (MvPolynomial.map (io : S.k →+* S.k))
    have hΦ : Φ.comp (MvPolynomial.bind₁ L').toRingHom = MvPolynomial.map (io : S.k →+* S.k) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [Φ]
      · intro s
        simp only [Φ, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.bind₁_X_right, MvPolynomial.map_X]
        exact hLL' s
    intro q1 q2 hq
    have h1 := congrArg Φ hq
    have h2 : ∀ q, Φ (MvPolynomial.bind₁ L' q) = MvPolynomial.map (io : S.k →+* S.k) q :=
      fun q => RingHom.congr_fun hΦ q
    rw [h2, h2] at h1
    exact MvPolynomial.map_injective _ io.injective h1

  set D' : Matrix (Fin (n + 2)) (Fin (n + 2)) S.k := D₀.gg * u.map D₀.j * D₀.gg⁻¹ with hD'def
  set hco : Fin (n + 2) → S.k :=
    fun s => coeff (Finsupp.single 0 1) (φ (τ' (pr.V1.Y s))) with hcodef
  have hY0 : ∀ s, constantCoeff (pr.V1.Y s) = 0 := fun s =>
    mem_seriesMaximalIdeal.1 (pr.V1.isParameters.mem_maximalIdeal s)
  have hemb0 : ∀ f : MvPowerSeries (Fin (n + 1)) S.k,
      coeff (Finsupp.single (0 : Fin (n + 2)) 1) (S.embA f) = 0 := by
    intro f
    show coeff (Finsupp.single (0 : Fin (n + 2)) 1) (MvPowerSeries.rename (R := S.k) Fin.succ f) = 0
    refine MvPowerSeries.coeff_rename_eq_zero (f := Fin.succ) (p := f) ?_
    rintro ⟨x, hx⟩
    have := congrArg (fun e => e 0) hx
    simp only [Finsupp.single_eq_same] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · exact zero_ne_one this
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
  have hΛ0 : ∀ l, linearPart (pr.V1.Y l) 0 = if l = 0 then 1 else 0 := by
    intro l
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
    · simp [ScalePair.V1, splitCentre, linearPart, hemb0, MvPowerSeries.coeff_X]
    · simp only [ScalePair.V1, splitCentre, Fin.cons_succ, linearPart, hemb0,
        if_neg (Fin.succ_ne_zero i)]
  have hlin1 : ∀ s, linearPart (τ' (pr.V1.Y s)) 0 = hco s := by
    intro s
    have h1 := SecondPointLinear.linearPart_eq_sum_of_straighten φ hφ
      (secondPointSymmetry_constantCoeff τ' (hY0 s))
    have h2 := congrFun h1 0
    rw [Finset.sum_apply] at h2
    simp only [Pi.smul_apply, smul_eq_mul, hΛ0, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    rw [h2]
    rfl
  have hlin2 : ∀ s, linearPart (τ' (pr.V1.Y s)) 0 = ∑ i, io.symm (Λ s i) * D' i 0 := by
    intro s
    have h1 := SecondPointLinear.linearPart_map_semilinear τ'.toRingHom (io.symm : S.k →+* S.k)
      D' (fun c => hτ'C c) (fun i => hτ'X i) (hY0 s)
    have h2 := congrFun h1 0
    exact h2
  have hcu : c.map D₀.j * u.map D₀.j = 1 := by
    rw [← Matrix.map_mul, hcdef, Matrix.nonsing_inv_mul _ hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have huc : u.map D₀.j * c.map D₀.j = 1 := by
    rw [← Matrix.map_mul, hcdef, Matrix.mul_nonsing_inv _ hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hDfix : ∀ i m, io (D' i m) = D' i m := by
    have hgg : D₀.gg.map io = D₀.gg * c.map D₀.j := by
      ext i l
      rw [Matrix.map_apply, hiogg]
    have hu' : (u.map D₀.j).map io = u.map D₀.j := by
      ext i l
      simp [hioj]
    have hginv : (D₀.gg⁻¹).map io = (D₀.gg * c.map D₀.j)⁻¹ := by
      symm
      apply Matrix.inv_eq_left_inv
      rw [← hgg]
      have := (Matrix.map_mul (L := D₀.gg⁻¹) (M := D₀.gg) (f := (io : S.k →+* S.k))).symm
      simp only [RingHom.coe_coe] at this
      rw [this, Matrix.nonsing_inv_mul _ D₀.gg_det]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have hcinv : (c.map D₀.j)⁻¹ = u.map D₀.j := Matrix.inv_eq_left_inv huc
    have hmap : D'.map io = D' := by
      have e1 := (Matrix.map_mul (L := D₀.gg * u.map D₀.j) (M := D₀.gg⁻¹)
        (f := (io : S.k →+* S.k)))
      have e2 := (Matrix.map_mul (L := D₀.gg) (M := u.map D₀.j) (f := (io : S.k →+* S.k)))
      simp only [RingHom.coe_coe] at e1 e2
      rw [hD'def, e1, e2, hgg, hu', hginv, Matrix.mul_inv_rev, hcinv]
      calc D₀.gg * c.map D₀.j * u.map D₀.j * (u.map D₀.j * D₀.gg⁻¹)
          = D₀.gg * (c.map D₀.j * u.map D₀.j) * (u.map D₀.j * D₀.gg⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = D₀.gg * u.map D₀.j * D₀.gg⁻¹ := by
            rw [hcu, Matrix.mul_one, Matrix.mul_assoc]
    intro i m
    have := congrFun (congrFun hmap i) m
    rwa [Matrix.map_apply] at this
  have hioco : ∀ s, io (hco s) = ((Λ * D₀.gg * u.map D₀.j).mulVec y) s := by
    intro s
    rw [← hlin1, hlin2, map_sum]
    simp only [map_mul, RingEquiv.apply_symm_apply, hDfix]
    rw [hydef, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    show _ = (Λ * D₀.gg * u.map D₀.j * D₀.gg⁻¹) s 0
    have e3 : Λ * D₀.gg * u.map D₀.j * D₀.gg⁻¹ = Λ * D' := by
      rw [hD'def]
      simp only [Matrix.mul_assoc]
    rw [e3, Matrix.mul_apply]

  have h0B : (0 : Fin (n + 2)) ∈ B :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, P.scale_not_isLow_zero (P.scale_Z1_pos heta sc).le⟩
  have hnotB : ∀ s, s ∉ B → P.IsLow sc.Z1 s := fun s hs => by
    by_contra h'
    exact hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  have hL'B : ∀ s ∈ B, L' s = ∑ l ∈ B,
      MvPolynomial.C (coeff (Finsupp.single l 1) (φ (τ' (pr.V1.Y s)))) * MvPolynomial.X l := by
    intro s hs
    have hsB : ¬ P.IsLow sc.Z1 s := (Finset.mem_filter.1 hs).2
    have hws : pr.V1.w s = S.maxWeight - sc.Xs := P.scale_om1_not_low hsB
    ext e
    rw [show L' s = WeightPart.weightPart pr.V1.w (pr.V1.w s) (φ (τ' (pr.V1.Y s))) from rfl,
      WeightPart.coeff_weightPart hωpos, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', mul_ite, mul_one, mul_zero]
    split_ifs with he
    · obtain ⟨l, hl, rfl⟩ := P.secondPoint_exp_of_weight_top heta sc (he.trans hws)
      rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hl'
        rw [if_neg]
        intro h''
        exact hl' (Finsupp.single_left_injective one_ne_zero h'')
      · intro hlB
        have hlB' : l ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
        exact absurd hlB' hlB
    · symm
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [if_neg]
      intro hle
      apply he
      rw [← hle, exponentWeight_single, hws]
      exact P.scale_om1_not_low (Finset.mem_filter.1 hl).2
  have hL'low : ∀ s, s ∉ B → ∀ e, MvPolynomial.coeff e (L' s) ≠ 0 → ∀ t ∈ (B : Set (Fin (n + 2))),
      e t = 0 := by
    intro s hs e he t ht
    have h1 := WeightPart.coeff_weightPart hωpos (pr.V1.w s) (φ (τ' (pr.V1.Y s))) e
    have hwe : exponentWeight pr.V1.w e = pr.V1.w s := by
      by_contra hne
      rw [if_neg hne] at h1
      exact he h1
    exact P.secondPoint_exp_avoid sc (hnotB s hs) hwe t (Finset.mem_filter.1 ht).2
  let evf : Fin (n + 2) → MvPolynomial (Fin (n + 2)) S.k := fun t =>
    if t ∈ B then (if t = 0 then 1 else 0) else MvPolynomial.X t
  have hevf : ∀ t, evf t = if t ∈ B then (if t = 0 then 1 else 0) else MvPolynomial.X t :=
    fun t => rfl
  have hevL' : ∀ s, MvPolynomial.bind₁ evf (L' s) =
      if s ∈ B then MvPolynomial.C (hco s) else L' s := by
    intro s
    split_ifs with hs
    · rw [hL'B s hs, map_sum]
      simp only [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · rw [hevf, if_pos h0B, if_pos rfl, mul_one]
      · intro l hl hl0
        rw [hevf, if_pos hl, if_neg hl0, mul_zero]
      · intro h'
        exact absurd h0B h'
    · exact secondPoint_bind₁_eq_self evf (B : Set (Fin (n + 2)))
        (fun t ht => by rw [hevf, if_neg (fun h => ht (Finset.mem_coe.2 h))]) (L' s) (hL'low s hs)
  have hevB : ∀ q, MvPolynomial.bind₁ evf (MvPolynomial.bind₁ L' q) = MvPolynomial.bind₁ L'
      (MvPolynomial.bind₁ (fun t => if t ∈ B then MvPolynomial.C (hco t) else MvPolynomial.X t) q) := by
    intro q
    rw [MvPolynomial.bind₁_bind₁, MvPolynomial.bind₁_bind₁]
    have hfun : (fun i => MvPolynomial.bind₁ evf (L' i)) = (fun i => MvPolynomial.bind₁ L'
        (if i ∈ B then MvPolynomial.C (hco i) else MvPolynomial.X i)) := by
      funext t
      rw [hevL']
      split_ifs
      · rw [MvPolynomial.bind₁_C_right]
      · rw [MvPolynomial.bind₁_X_right]
    rw [hfun]
  have hρne : MvPolynomial.bind₁ (fun t => if t ∈ B then MvPolynomial.C (hco t)
      else MvPolynomial.X t) (MvPolynomial.map (io.symm : S.k →+* S.k) F) ≠ 0 := by
    intro h0
    apply hρu
    have h1 := congrArg (MvPolynomial.map (io : S.k →+* S.k)) h0
    rw [MvPolynomial.map_bind₁, map_zero, MvPolynomial.map_map, RingEquiv.comp_symm,
      MvPolynomial.map_id] at h1
    have hfun : (fun t => MvPolynomial.map (io : S.k →+* S.k)
        (if t ∈ B then MvPolynomial.C (hco t) else MvPolynomial.X t)) =
        (fun s => if s ∈ B then MvPolynomial.C ((Λ * D₀.gg * u.map D₀.j).mulVec y s)
          else MvPolynomial.X s) := by
      funext t
      split_ifs with ht
      · rw [MvPolynomial.map_C, ← hioco t]
        rfl
      · rw [MvPolynomial.map_X]
    rw [hfun] at h1
    exact h1
  have hevne : MvPolynomial.bind₁ evf (WeightPart.weightPart pr.V1.w w0 (φ (τ' Q0))) ≠ 0 := by
    rw [hTRQ, hevB]
    intro h0
    exact hρne (hinj (h0.trans (map_zero _).symm))
  obtain ⟨e1, he1, he1B⟩ := secondPoint_exists_of_bind₁_ne_zero evf
    {t | t ∈ B ∧ t ≠ 0} (fun t ht => by rw [hevf, if_pos ht.1, if_neg ht.2]) _ hevne

  set Q := τ' Q0 with hQdef
  have h1w : exponentWeight pr.V1.w e1 = w0 ∧ coeff e1 (φ Q) ≠ 0 := by
    have h1 := WeightPart.coeff_weightPart hωpos w0 (φ Q) e1
    by_cases hw1 : exponentWeight pr.V1.w e1 = w0
    · rw [if_pos hw1] at h1
      exact ⟨hw1, fun h0 => he1 (h1.trans h0)⟩
    · rw [if_neg hw1] at h1
      exact absurd h1 he1
  have hQmem : Q ∈ pr.V1.ideal w0 :=
    WeightPart.map_mem pr.V1 τ'.toRingHom (fun s => hτ'V1 s) hQ0mem
  have hQmin : ∀ e, coeff e (φ Q) ≠ 0 → w0 ≤ exponentWeight pr.V1.w e :=
    (pr.V1.mem_ideal_iff hφ w0 Q).1 hQmem
  set Sw := (WeightPart.exps pr.V1.w w0).filter (fun e => coeff e (φ Q) ≠ 0) with hSwdef
  have hmemSw : ∀ e, e ∈ Sw ↔ exponentWeight pr.V1.w e = w0 ∧ coeff e (φ Q) ≠ 0 := by
    intro e
    rw [hSwdef, Finset.mem_filter, WeightPart.mem_exps hωpos]
  obtain ⟨es, hes, hmax⟩ := Sw.exists_max_image (fun e => (MonomialOrder.lex).toSyn e)
    ⟨e1, (hmemSw e1).2 h1w⟩
  obtain ⟨hwes, hces⟩ := (hmemSw es).1 hes
  have hbl1 : (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e1 i) = e1 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 2))]
    · intro t ht ht0
      exact he1B t ⟨ht, ht0⟩
    · intro h'
      exact absurd h0B h'
  have hbleq := P.secondPoint_blDeg_eq sc (hwes.trans h1w.1.symm)
  have hesB : ∀ t ∈ B, t ≠ 0 → es t = 0 := by
    intro t ht ht0
    by_contra hne
    have hsum : es 0 + es t ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), es i := by
      rw [← Finset.sum_pair (Ne.symm ht0)]
      refine Finset.sum_le_sum_of_subset ?_
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h0B
      · rw [Finset.mem_singleton.1 hx]
        exact ht
    have hlt0 : es 0 < e1 0 := by omega
    have hlex : (MonomialOrder.lex).toSyn es < (MonomialOrder.lex).toSyn e1 := by
      rw [← MonomialOrder.lex_lt_iff.symm.trans Iff.rfl]
      exact MonomialOrder.lex_lt_iff.2
        (Finsupp.Lex.lt_iff.2 ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), hlt0⟩)
    exact absurd (hmax e1 ((hmemSw e1).2 h1w)) (not_le.2 hlex)
  have hes0 : (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), es i) = es 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 2))]
    · intro t ht ht0
      exact hesB t ht ht0
    · intro h'
      exact absurd h0B h'

  have hvalQ : pr.V1.value Q = ENNReal.ofReal w0 := by
    rw [pr.V1.value_eq_iInf hφ, ← hwes]
    exact WeightedInitialForm.weightInf_eq hces (fun e he => hwes ▸ hQmin e he)
  have hubQ : S.ubar Q0 ≤ S.ubar Q :=
    iSup₂_le fun a ha => le_iSup₂ (f := fun (c : ℝ≥0) (_ : Q ∈ S.Fbar c) => (c : ℝ≥0∞)) a
      (hτ'F a Q0 ha)
  have hltQ : pr.V1.value Q < S.ubar Q := by
    rw [hvalQ, ← hval0]
    exact lt_of_lt_of_le hlt hubQ
  have hV0dom : S.Dominates pr.V0 :=
    P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates
  have hleQ : S.ubar Q ≤ pr.V0.value Q := scale_le_value_of_dominates hV0dom Q
  have hV0es : pr.V0.value Q ≤ ENNReal.ofReal (exponentWeight pr.V0.w es) := by
    rw [pr.V0.value_eq_iInf hφ0]
    exact iInf₂_le es hces
  have hwlt : w0 < exponentWeight pr.V0.w es := by
    have h1 : ENNReal.ofReal w0 < ENNReal.ofReal (exponentWeight pr.V0.w es) := by
      rw [← hvalQ]
      exact lt_of_lt_of_le hltQ (hleQ.trans hV0es)
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  have hdiff := P.scale_weight_diff heta sc pr es
  have hlow : ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), es i : ℕ) : ℝ) =
      ∑ i : Fin (n + 1), ((Finsupp.tail es i : ℕ) : ℝ) := by
    rw [Finset.sum_filter, Fin.sum_univ_succ,
      if_neg (P.scale_not_isLow_zero (P.scale_Z1_pos heta sc).le), zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.tail_apply]
    split_ifs with hi
    · rfl
    · rw [hesB i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) (Fin.succ_ne_zero i)]
  have hw1 : exponentWeight (P.om1 sc.Z1 sc.Xs) es = w0 := hwes
  rw [hes0, hlow, hw1] at hdiff
  set j := es 0 with hjdef
  set ga := Finsupp.tail es with hgadef
  have hcons : Finsupp.cons j ga = es := Finsupp.cons_tail es
  set Lr := ∑ i : Fin (n + 1), ((ga i : ℕ) : ℝ) with hLrdef
  obtain ⟨hgap1, hgap2⟩ := P.scale_Za_gap heta sc pr
  have hZ1pos := P.scale_Z1_pos heta sc
  have hX0 := P.scale_Xs_nonneg heta sc
  have hM1 := P.scale_one_le_constM
  have hMpos : 0 < P.constM := lt_of_lt_of_le one_pos hM1
  have hXM : sc.Xs * P.constM ≤ sc.Z1 := (le_div_iff₀ hMpos).1 sc.Xs_le
  have hLr0 : 0 ≤ Lr := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hkey : (sc.Z1 - pr.Za) * Lr < sc.Xs * j := by linarith
  have hj1 : 1 ≤ j := by
    by_contra hj
    push Not at hj
    have hj0 : j = 0 := by omega
    rw [hj0, Nat.cast_zero, mul_zero] at hkey
    have : 0 ≤ (sc.Z1 - pr.Za) * Lr := mul_nonneg (by linarith) hLr0
    linarith
  have hdeg : (ga.degree : ℝ) = Lr := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have hgalow : ∀ i, ga i ≠ 0 → P.IsLow sc.Z1 i.succ := by
    intro i hi
    by_contra hnl
    exact hi (hesB i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnl⟩) (Fin.succ_ne_zero i))
  have hJr : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hdegM : (ga.degree : ℝ) < 2 * j / P.constM := by
    rw [hdeg, lt_div_iff₀ hMpos]
    have k1 : 49 / 50 * sc.Z1 * Lr ≤ (sc.Z1 - pr.Za) * Lr :=
      mul_le_mul_of_nonneg_right hgap1 hLr0
    have k2 : sc.Xs * j * P.constM ≤ sc.Z1 * j := by nlinarith
    have k3 : 49 / 50 * sc.Z1 * Lr * P.constM < sc.Z1 * j := by nlinarith
    have k4 : 49 / 50 * (Lr * P.constM) < j := by
      have : sc.Z1 * (49 / 50 * (Lr * P.constM)) < sc.Z1 * j := by nlinarith
      exact lt_of_mul_lt_mul_left this hZ1pos.le
    nlinarith
  have hstar : (j : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i +
      sc.Z1 * ga.degree ≤ w0 := by
    rw [← hw1, exponentWeight, Fin.sum_univ_succ (n := n + 1), P.scale_om1_zero heta sc, hdeg]
    have hterm : ∀ i : Fin (n + 1), (ga i : ℝ) * (sc.Z1 + P.b i) ≤
        (es i.succ : ℝ) * P.om1 sc.Z1 sc.Xs i.succ := by
      intro i
      rw [show (es i.succ : ℝ) = (ga i : ℝ) from rfl]
      by_cases hi : ga i = 0
      · simp [hi]
      · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := P.scale_om1_ge_low heta sc (hgalow i hi)
        rw [scale_bExt_succ] at this
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have e1 : ∑ i : Fin (n + 1), (ga i : ℝ) * (sc.Z1 + P.b i) =
        ∑ i, (ga i : ℝ) * P.b i + sc.Z1 * Lr := by
      rw [hLrdef, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1] at hsum
    have e2 : (es 0 : ℝ) = j := rfl
    rw [e2]
    linarith
  refine ⟨Q, j, ga, MonomialOrder.lex, φ, hφ, hj1, hgalow, hdegM, ?_, ?_, ?_, ?_⟩
  · rw [hcons]
    exact hces
  · rw [hcons, hvalQ, hw1]
  · intro e he hwe
    rw [hcons] at hwe ⊢
    exact hmax e ((hmemSw e).2 ⟨hwe.trans hwes, he⟩)
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hstar) (hvalQ ▸ hltQ)

end ProjectedData

end LimitLemma

end LargeCharacteristic

end

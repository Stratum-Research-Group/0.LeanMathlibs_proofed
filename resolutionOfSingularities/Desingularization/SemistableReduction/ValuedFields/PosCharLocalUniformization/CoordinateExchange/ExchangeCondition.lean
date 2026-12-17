import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.PartialDerivative
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem exchangeCondition_of_separable (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hH : ValuedFieldExtensions.MultivariateHenselLemma k Ω w) (hF : HasFarPrimitiveElement k Ω w) : ExchangeCondition k Ω w := by
  classical
  intro l S θ G Gt d i a T z hStd hGt hDual ha hz hza
  obtain ⟨-, -, -, hG0, hG1, hR⟩ := hStd
  have hground :=
    hw.resolve_left fun h => absurd (h S.π S.pi_ne) (ne_of_lt S.pi_lt)
  obtain ⟨μ, e, hx0l, hμ0, hμ1, hν0, hν1, hνR, hdx0, hx0At, hx0t, hcase⟩ := exists_exchange_data S d hDual i
  have ht : ∀ j, S.parameter j ∈ S.R := change_uniformizer_mem S
  have hx0R : S.x0 ∈ S.R := S.x0_mem.1
  have hθR : θ ∈ S.R := by
    rw [hR]; exact le_center _ (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton θ)))
  have htl : ∀ j, S.parameter j ∈ l := fun j => change_mem_fractionField S (ht j)
  have hθl : θ ∈ l := change_mem_fractionField S hθR
  have ht1 : ∀ j, w (S.parameter j) ≤ 1 := fun j => valuation_change_le_one S (ht j)
  have hθ1 : w θ ≤ 1 := valuation_change_le_one S hθR
  have hx01 : w S.x0 ≤ 1 := valuation_change_le_one S hx0R
  have ha1 : w (a : Ω) ≤ 1 := valuation_change_le_one S ha
  have he1 : w e ≤ 1 := by rcases i with i0 | i0 <;> simp only [Sum.elim_inl, Sum.elim_inr] at hcase <;> simp [hcase.2.2]
  have hsup : S.base ⊔ Algebra.adjoin (valuationRing k w) {θ} ≤ Algebra.adjoin (valuationRing k w) (insert θ (Set.range (translatedCoordinate S))) := by
    refine sup_le ?_ (Algebra.adjoin_mono ?_)
    · unfold MonomialChart.base
      refine Algebra.adjoin_mono ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact Set.mem_insert_of_mem _ ⟨none, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨some j, rfl⟩
    · rintro _ rfl; exact Set.mem_insert _ _
  have ha' : (a : Ω) ∈ center w (S.base ⊔ Algebra.adjoin (valuationRing k w) {θ}) := hR ▸ ha
  obtain ⟨g0, hg0, h0, hh0, hh1, hag⟩ := (mem_center (w := w)).1 ha'
  obtain ⟨P, hP⟩ : ∃ P : (MvPolynomial (Option S.Index) (valuationRing k w))[X], g0 = (specialization P (translatedCoordinate S)).eval θ :=
    mem_adjoin_of_polynomial_C (hsup hg0)
  obtain ⟨Q, hQ⟩ : ∃ Q : (MvPolynomial (Option S.Index) (valuationRing k w))[X], h0 = (specialization Q (translatedCoordinate S)).eval θ :=
    mem_adjoin_of_polynomial_C (hsup hh0)
  have hh00 : h0 ≠ 0 := fun h => by rw [h, map_zero] at hh1; exact zero_ne_one hh1
  have haQ : (a : Ω) * h0 = g0 := by rw [hag]; field_simp
  set sb := chartSubring (R := valuationRing k w) (chartValuationMap S i) (MvPolynomial.X 1) with hsb
  obtain ⟨U2, hU2d⟩ : ∃ U2 : MvPolynomial (Fin 3) Ω, U2 = Sum.elim
      (fun i0 => MvPolynomial.C (S.x i0 * S.x0)⁻¹ * (MvPolynomial.X 0 * MvPolynomial.X 2) - 1)
      (fun _ => MvPolynomial.X 2 - MvPolynomial.C S.x0) i := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U : Fin 3 → MvPolynomial (Fin 3) Ω,
      U = ![sb Gt, sb P - MvPolynomial.C z * sb Q, U2] := ⟨_, rfl⟩
  have hU0 : U 0 = sb Gt := by rw [hUd]; rfl
  have hU1 : U 1 = sb P - MvPolynomial.C z * sb Q := by rw [hUd]; rfl
  have hU2 : U 2 = U2 := by rw [hUd]; rfl
  obtain ⟨N, hNd⟩ : ∃ N : Fin 3 → MvPolynomial (Fin 3) Ω,
      N = fun m => MvPolynomial.aeval (chartRelation (S.parameter i) S.x0 (S.valuation i) μ) (U m) := ⟨_, rfl⟩
  have hevN : ∀ y m, MvPolynomial.eval y (N m) =
      MvPolynomial.eval ![S.parameter i + S.valuation i * y 0, y 1, S.x0 + μ * y 2] (U m) := by
    intro y m; rw [hNd]; simp only; rw [eval_aeval_three_variables, eval_relation]
  let babs : Fin 3 → Ω := ![S.parameter i, θ, S.x0]
  let b0 : Fin 3 → Ω := ![0, θ, 0]
  have hgb : (![S.parameter i + S.valuation i * b0 0, b0 1, S.x0 + μ * b0 2] : Fin 3 → Ω) = babs := by
    funext n; fin_cases n <;> simp [b0, babs]
  have hsbb : ∀ H, MvPolynomial.eval babs (sb H) = (specialization H (translatedCoordinate S)).eval θ := by
    intro H; rw [hsb, eval_sub_algHom_apply]; exact congrArg (fun f => (specialization H f).eval θ) (translate_X_eq S i)
  have hU0b : MvPolynomial.eval babs (U 0) = 0 := by rw [hU0, hsbb, hGt]; exact hG0
  have hU1b : MvPolynomial.eval babs (U 1) = h0 * ((a : Ω) - z) := by
    rw [hU1]; simp only [map_sub, map_mul, MvPolynomial.eval_C]; rw [hsbb, hsbb, ← hP, ← hQ, ← haQ]; ring
  have hxi0 : ∀ i0 : Fin S.r, i = Sum.inl i0 → S.x i0 * S.x0 ≠ 0 := by
    intro i0 hi; subst hi
    simp only [Sum.elim_inl] at hcase
    exact mul_ne_zero (by simpa [MonomialChart.valuation] using hν0) (by rw [← hcase.2.1]; exact hμ0)
  have hU2b : MvPolynomial.eval babs (U 2) = 0 := by
    rw [hU2, hU2d]
    rcases i with i0 | i0
    · simp only [Sum.elim_inl, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_one]
      show (S.x i0 * S.x0)⁻¹ * (S.x i0 * S.x0) - 1 = 0
      rw [inv_mul_cancel₀ (hxi0 i0 rfl), sub_self]
    · simp only [Sum.elim_inr, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      show S.x0 - S.x0 = 0
      exact sub_self _
  let sl : Option S.Index → l := fun o => Option.elim o ⟨S.x0, hx0l⟩ (fun j => ⟨S.parameter j, htl j⟩)
  have hsl : ∀ o, ((sl o : l) : Ω) = translatedCoordinate S o := fun o => by rcases o with _ | j <;> rfl
  let θl : l := ⟨θ, hθl⟩
  let cc : Fin 3 → Ω := ![S.valuation i, d i θl, -(e * μ)]
  have hc : ∀ H, d i (chartCoordinateMap (w := w) sl θl H) = ∑ n, MvPolynomial.eval babs (MvPolynomial.pderiv n (sb H)) * cc n := by
    intro H
    refine exists_chain_three (d i) sl θl (chartValuationMap S i) babs cc (fun o => ?_) rfl rfl (fun o => ?_) H
    · rw [hsl]
      have h1 := congrFun (eval_algHom_apply S i babs) o
      rw [h1]; exact congrFun (translate_X_eq S i) o
    · rcases o with _ | j
      · simp [chartValuationMap, Fin.sum_univ_three, MvPolynomial.pderiv_X, cc, sl]; exact hdx0
      · by_cases hj : j = i
        · subst hj
          simp [chartValuationMap, Fin.sum_univ_three, MvPolynomial.pderiv_X, cc, sl]
          rw [hDual j j _ rfl, if_pos rfl]
        · simp [chartValuationMap, hj, Fin.sum_univ_three, sl]
          rw [hDual i j _ rfl, if_neg (Ne.symm hj)]
  have hevl : ∀ H, ((chartCoordinateMap (w := w) sl θl H : l) : Ω) = (specialization H (translatedCoordinate S)).eval θ := by
    intro H; rw [coe_eval, show (fun o => ((sl o : l) : Ω)) = translatedCoordinate S from funext hsl]; rfl
  set Gn : Fin 3 → Ω := fun n => MvPolynomial.eval babs (MvPolynomial.pderiv n (sb Gt)) with hGn
  set Pn : Fin 3 → Ω := fun n => MvPolynomial.eval babs (MvPolynomial.pderiv n (sb P)) with hPn
  set Qn : Fin 3 → Ω := fun n => MvPolynomial.eval babs (MvPolynomial.pderiv n (sb Q)) with hQn
  set dθ := d i θl with hdθ
  set dP := d i (chartCoordinateMap (w := w) sl θl P) with hdP
  set dQ := d i (chartCoordinateMap (w := w) sl θl Q) with hdQ
  have eG : 0 = Gn 0 * S.valuation i + Gn 1 * dθ + Gn 2 * -(e * μ) := by
    have h := hc Gt
    rw [show chartCoordinateMap (w := w) sl θl Gt = 0 from Subtype.ext (by rw [hevl, hGt]; exact hG0), map_zero,
      Fin.sum_univ_three] at h
    exact h
  have eP : dP = Pn 0 * S.valuation i + Pn 1 * dθ + Pn 2 * -(e * μ) := by rw [hdP, hc P, Fin.sum_univ_three]; rfl
  have eQ : dQ = Qn 0 * S.valuation i + Qn 1 * dθ + Qn 2 * -(e * μ) := by rw [hdQ, hc Q, Fin.sum_univ_three]; rfl
  have e4 : (a : Ω) * dQ + h0 * d i a = dP := by
    have hl : a * chartCoordinateMap (w := w) sl θl Q = chartCoordinateMap (w := w) sl θl P := Subtype.ext (by
      push_cast; rw [hevl, hevl, ← hP, ← hQ]; exact haQ)
    have := congrArg (d i) hl
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, hevl, ← hQ] at this
    rw [hdQ, hdP, ← this]
  have hsbI : ∀ H, sb H ∈ chartResidueMap (Fin 3) w.integer := fun H => sub_algHom_apply_integral S i ht1 H
  have hbabs1 : ∀ j, w (babs j) ≤ 1 := by intro j; fin_cases j <;> simp [babs, ht1, hθ1, hx01]
  have hpd : ∀ H n, w (MvPolynomial.eval babs (MvPolynomial.pderiv n (sb H))) ≤ 1 :=
    fun H n => valuation_eval_le_one w (pderiv_integral_coeff (hsbI H) n) hbabs1
  have hG1' : Gn 1 = (derivative G).eval θ := by
    rw [hGn]; simp only
    rw [hsb, pderiv_one_sub_eq (algHom_pderiv_one S i), eval_algHom_apply, ← hGt]
    exact congrArg (fun f => (derivative (specialization Gt f)).eval θ) (translate_X_eq S i)
  have hwG1 : w (Gn 1) = 1 := by rw [hG1']; exact hG1
  have heμ : w (-(e * μ)) ≤ 1 := by rw [Valuation.map_neg, map_mul]; exact mul_le_one' he1 hμ1
  have hdθ1 : w dθ ≤ 1 := by
    have h' : Gn 1 * dθ = -(Gn 0 * S.valuation i + Gn 2 * -(e * μ)) := by linear_combination -eG
    have := congrArg w h'
    rw [map_mul, hwG1, one_mul, Valuation.map_neg] at this
    rw [this]
    exact (w.map_add _ _).trans (max_le (by rw [map_mul]; exact mul_le_one' (hpd Gt 0) hν1)
      (by rw [map_mul]; exact mul_le_one' (hpd Gt 2) heμ))
  have hsum : ∀ (A : Fin 3 → Ω), (∀ n, w (A n) ≤ 1) → w (A 0 * S.valuation i + A 1 * dθ + A 2 * -(e * μ)) ≤ 1 := by
    intro A hA
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_) <;> rw [map_mul]
    exacts [mul_le_one' (hA 0) hν1, mul_le_one' (hA 1) hdθ1, mul_le_one' (hA 2) heμ]
  have hdQ1 : w dQ ≤ 1 := by rw [eQ]; exact hsum Qn (hpd Q)
  have hdP1 : w dP ≤ 1 := by rw [eP]; exact hsum Pn (hpd P)
  have hDa1 : w (d i a) ≤ 1 := by
    have h' : h0 * d i a = dP - (a : Ω) * dQ := by linear_combination e4
    have := congrArg w h'
    rw [map_mul, hh1, one_mul] at this
    rw [this]; exact w.map_sub_le hdP1 (by rw [map_mul]; exact mul_le_one' ha1 hdQ1)
  have hDa0 : 0 < w (d i a) := pos_iff_ne_zero.2 fun h => by rw [h] at hza; simp at hza
  have hza2 : w (z - a) < w (d i a) ^ 2 := lt_of_lt_of_le hza (mul_le_of_le_one_left' hν1)
  have hza1 : w (z - a) < w (d i a) := lt_of_lt_of_le hza2 (by rw [sq]; exact mul_le_of_le_one_left' hDa1)
  have hz1 : w z ≤ 1 := by
    have e' : z = (z - a) + a := by ring
    rw [e']; exact (w.map_add _ _).trans (max_le (hza1.le.trans hDa1) ha1)
  have hdA : dP - z * dQ = (Pn 0 - z * Qn 0) * S.valuation i + (Pn 1 - z * Qn 1) * dθ + (Pn 2 - z * Qn 2) * -(e * μ) := by
    rw [eP, eQ]; ring
  have hAn : ∀ n, MvPolynomial.eval babs (MvPolynomial.pderiv n (U 1)) = Pn n - z * Qn n := by
    intro n; rw [hU1]; simp [MvPolynomial.pderiv_C_mul, hPn, hQn]
  have hdet : ∀ r : Fin 3 → Ω, (∀ n, MvPolynomial.eval babs (MvPolynomial.pderiv n (U 2)) = r n) →
      chartParameterMap U babs = Gn 0 * (Pn 1 - z * Qn 1) * r 2 - Gn 0 * (Pn 2 - z * Qn 2) * r 1 -
        Gn 1 * (Pn 0 - z * Qn 0) * r 2 + Gn 1 * (Pn 2 - z * Qn 2) * r 0 + Gn 2 * (Pn 0 - z * Qn 0) * r 1 -
        Gn 2 * (Pn 1 - z * Qn 1) * r 0 := by
    intro r hr
    simp only [chartParameterMap, Matrix.det_fin_three, Matrix.of_apply]
    rw [hAn, hAn, hAn, hr, hr, hr, hU0]
  have hJU : S.valuation i * μ * chartParameterMap U babs = -(Gn 1 * (dP - z * dQ)) := by
    rcases i with i0 | i0
    · simp only [Sum.elim_inl] at hcase
      obtain ⟨-, hμ, he⟩ := hcase
      have hνx : S.valuation (Sum.inl i0) = S.x i0 := rfl
      have hr : ∀ n, MvPolynomial.eval babs (MvPolynomial.pderiv n (U 2)) =
          ![(S.x i0 * S.x0)⁻¹ * S.x0, 0, (S.x i0 * S.x0)⁻¹ * S.x i0] n := by
        intro n; rw [hU2, hU2d]
        fin_cases n <;> simp [MvPolynomial.pderiv_X, Pi.single_apply, babs] <;> first | rfl | exact Or.inl rfl
      rw [hdet _ hr]
      rw [hμ] at eG hdA ⊢; rw [he] at eG hdA
      rw [hνx] at eG hdA ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (S.x i0 * (Gn 0 * (Pn 1 - z * Qn 1) - Gn 1 * (Pn 0 - z * Qn 0)) +
        S.x0 * (Gn 1 * (Pn 2 - z * Qn 2) - Gn 2 * (Pn 1 - z * Qn 1))) * (inv_mul_cancel₀ (hxi0 i0 rfl)) -
        (Pn 1 - z * Qn 1) * eG + Gn 1 * hdA
    · simp only [Sum.elim_inr] at hcase
      obtain ⟨-, hμ, he⟩ := hcase
      have hr : ∀ n, MvPolynomial.eval babs (MvPolynomial.pderiv n (U 2)) = ![0, 0, 1] n := by
        intro n; rw [hU2, hU2d]
        fin_cases n <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]
      rw [hdet _ hr]
      rw [hμ] at eG hdA ⊢; rw [he] at eG hdA
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -(Pn 1 - z * Qn 1) * eG + Gn 1 * hdA
  have hdA' : dP - z * dQ = h0 * d i a + ((a : Ω) - z) * dQ := by linear_combination -e4
  have hwdA : w (dP - z * dQ) = w (d i a) := by
    have hlt : w (((a : Ω) - z) * dQ) < w (h0 * d i a) := by
      rw [map_mul, map_mul, hh1, one_mul, Valuation.map_sub_swap w]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hdQ1) hza1
    rw [hdA', w.map_add_eq_of_lt_left hlt, map_mul, hh1, one_mul]
  have hJ : chartParameterMap N b0 = S.valuation i * μ * chartParameterMap U babs := by
    rw [hNd]; exact (det_jacobian_aeval_three U (S.parameter i) S.x0 (S.valuation i) μ b0).trans (by rw [hgb])
  have hwJ : w (chartParameterMap N b0) = w (d i a) := by
    rw [hJ, hJU, Valuation.map_neg, map_mul, hwG1, one_mul, hwdA]
  have hμx : w μ ≤ 1 := hμ1
  have hNI : ∀ m, N m ∈ chartResidueMap (Fin 3) w.integer := by
    intro m
    have hg := relation_mem (w := w) (ht1 i) hx01 hν1 hμ1
    rw [hNd]; simp only
    fin_cases m
    · show MvPolynomial.aeval _ (U 0) ∈ _
      rw [show U 0 = sb Gt from hU0]; exact relation_mem_span S i (ht1 i) hx01 hν1 hμ1 ht1 Gt
    · show MvPolynomial.aeval _ (U 1) ∈ _
      rw [show U 1 = sb P - MvPolynomial.C z * sb Q from hU1, map_sub, map_mul, MvPolynomial.aeval_C]
      exact sub_mem (relation_mem_span S i (ht1 i) hx01 hν1 hμ1 ht1 P)
        (mul_mem (integral_C ((Valuation.mem_integer_iff _ _).2 hz1)) (relation_mem_span S i (ht1 i) hx01 hν1 hμ1 ht1 Q))
    · show MvPolynomial.aeval _ (U 2) ∈ _
      rw [show U 2 = U2 from hU2, hU2d]
      rcases i with i0 | i0
      · simp only [Sum.elim_inl] at hcase ⊢
        obtain ⟨-, hμ, -⟩ := hcase
        have hid : MvPolynomial.aeval (chartRelation (S.parameter (Sum.inl i0)) S.x0 (S.valuation (Sum.inl i0)) μ)
            (MvPolynomial.C (S.x i0 * S.x0)⁻¹ * (MvPolynomial.X 0 * MvPolynomial.X 2) - 1 : MvPolynomial (Fin 3) Ω) =
            MvPolynomial.C ((S.x i0 * S.x0)⁻¹ * (S.x i0 * S.x0)) * ((1 + MvPolynomial.X 0) * (1 + MvPolynomial.X 2)) - 1 := by
          rw [hμ]
          simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X, chartRelation,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          show _ = _
          simp only [MvPolynomial.algebraMap_eq, map_mul]
          have h1 : S.parameter (Sum.inl i0) = S.x i0 := rfl
          have h2 : S.valuation (Sum.inl i0) = S.x i0 := rfl
          rw [h1, h2]; ring
        rw [hid, inv_mul_cancel₀ (hxi0 i0 rfl), map_one, one_mul]
        exact sub_mem (mul_mem (add_mem (one_mem _) (integral_X _ _)) (add_mem (one_mem _) (integral_X _ _))) (one_mem _)
      · simp only [Sum.elim_inr]
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        exact sub_mem (hg 2) (integral_C ((Valuation.mem_integer_iff _ _).2 hx01))
  have hNb : ∀ m, w (MvPolynomial.eval b0 (N m)) ≤ w (z - a) := by
    intro m; rw [hevN, hgb]
    fin_cases m
    · show w (MvPolynomial.eval babs (U 0)) ≤ _; rw [hU0b]; simp
    · show w (MvPolynomial.eval babs (U 1)) ≤ _
      rw [hU1b, map_mul, hh1, one_mul, Valuation.map_sub_swap w]
    · show w (MvPolynomial.eval babs (U 2)) ≤ _; rw [hU2b]; simp
  have hb01 : ∀ j, w (b0 j) ≤ 1 := by intro j; fin_cases j <;> simp [b0, hθ1]
  have hmt : ∀ x : Ω, x ∈ henselization w (⊤ : IntermediateField k Ω) := fun x => by
    refine ⟨?_, fun ε hε => ⟨x, IntermediateField.mem_top, by simpa using hε⟩⟩
    have := isSeparable_algebraMap (K := Ω) (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k Ω))
    simpa using this
  obtain ⟨X', -, hXz, hXJ, hXδ, huniq⟩ := hH ⊤ 3 N b0 (chartParameterMap N b0)
    (fun m dd => ⟨hmt _, (Valuation.mem_integer_iff _ _).1 (integral_coeff (hNI m) dd)⟩)
    (fun j => ⟨hmt _, hb01 j⟩) rfl
    (fun m => by rw [hwJ]; exact lt_of_le_of_lt (hNb m) hza2)
  rw [hwJ] at hXJ hXδ huniq
  set w₀ := S.parameter i + S.valuation i * X' 0 with hw₀d
  set θ₀ := X' 1 with hθ₀d
  set x0' := S.x0 + μ * X' 2 with hx0'd
  have hYabs : ∀ m, MvPolynomial.eval ![w₀, θ₀, x0'] (U m) = 0 := fun m => by rw [← hevN]; exact hXz m
  have hX0 : w (X' 0) < w (d i a) := by simpa [b0] using hXJ 0
  have hX1 : w (X' 1 - θ) < w (d i a) := by simpa [b0] using hXJ 1
  have hwν0 : 0 < w (S.valuation i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hν0)
  have hdw : S.parameter i - w₀ = -(S.valuation i * X' 0) := by rw [hw₀d]; ring
  have hdw1 : w (S.parameter i - w₀) < w (S.valuation i) * w (d i a) := by
    rw [hdw, Valuation.map_neg, map_mul]; exact mul_lt_mul_of_pos_left hX0 hwν0
  have hdw2 : w (S.parameter i - w₀) * w (d i a) ≤ w (S.valuation i) * w (z - a) := by
    rw [hdw, Valuation.map_neg, map_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [b0] using hXδ _ hNb 0) zero_le
  have hw₀ne : Sum.elim (fun _ => w₀ ≠ 0) (fun _ => True) i := by
    rcases i with i0 | i0
    · show w₀ ≠ 0
      intro h0'
      have h1 : w (S.parameter (Sum.inl i0) - w₀) < w (S.valuation (Sum.inl i0)) :=
        lt_of_lt_of_le hdw1 (mul_le_of_le_one_right' hDa1)
      rw [h0', sub_zero] at h1
      exact lt_irrefl _ h1
    · trivial
  have hx0' : x0' = centerCoordinateAt S i w₀ := by
    have h := hYabs 2
    rw [hU2, hU2d] at h
    rw [hx0At w₀ x0' hw₀ne]
    rcases i with i0 | i0
    · simp only [Sum.elim_inl, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_one] at h ⊢
      have hne : w₀ ≠ 0 := hw₀ne
      change (S.x i0 * S.x0)⁻¹ * (w₀ * x0') - 1 = 0 at h
      rw [eq_div_iff hne]
      have h2 : (S.x i0 * S.x0)⁻¹ * (w₀ * x0') = 1 := sub_eq_zero.1 h
      rw [inv_mul_eq_one₀ (hxi0 i0 rfl)] at h2
      rw [mul_comm]; exact h2.symm
    · simp only [Sum.elim_inr, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X] at h ⊢
      exact sub_eq_zero.1 h
  have hsol : ∀ H, MvPolynomial.eval ![w₀, θ₀, x0'] (sb H) = (specialization H (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ := by
    intro H; rw [hsb, eval_sub_algHom_apply]
    exact congrArg (fun f => (specialization H f).eval θ₀) (update_eq S i w₀ x0' hx0')
  have c1 : (specialization Gt (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ = 0 := by rw [← hsol, ← hU0]; exact hYabs 0
  have hPQ : (specialization P (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ = z * (specialization Q (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ := by
    have h := hYabs 1
    rw [hU1, map_sub, map_mul, MvPolynomial.eval_C, hsol, hsol] at h
    exact sub_eq_zero.1 h
  have c2 : w (θ - θ₀) < 1 := by
    rw [Valuation.map_sub_swap w]; exact lt_of_lt_of_le hX1 hDa1
  set F' := IntermediateField.adjoin k (grading S i T) with hF'd
  have hgrdF : ∀ j, j ≠ i → S.parameter j ∈ F' := fun j hj =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)
  have hzF : z ∈ F' :=
    Algebra.adjoin_le (S := F'.toSubalgebra.restrictScalars (valuationRing k w)) (IntermediateField.subset_adjoin k _) hz
  have hπF : algebraMap k Ω S.π ∈ F' := F'.algebraMap_mem _
  have hUF : ∀ m, U m ∈ chartResidueMap (Fin 3) F'.toSubalgebra.toSubring := by
    intro m; fin_cases m
    · show U 0 ∈ _; rw [hU0]; exact sub_algHom_apply_field S i T Gt
    · show U 1 ∈ _; rw [hU1]
      exact sub_mem (sub_algHom_apply_field S i T P) (mul_mem (integral_C hzF) (sub_algHom_apply_field S i T Q))
    · show U 2 ∈ _; rw [hU2, hU2d]
      rcases i with i0 | i0
      · simp only [Sum.elim_inl]
        have hp : (∏ j ∈ Finset.univ.erase i0, S.x j) ∈ F' := prod_mem fun j hj =>
          hgrdF (Sum.inl j) (fun h => (Finset.ne_of_mem_erase hj) (Sum.inl_injective h))
        have hne : (∏ j ∈ Finset.univ.erase i0, S.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
        have hc : S.x i0 * S.x0 = algebraMap k Ω S.π / ∏ j ∈ Finset.univ.erase i0, S.x j := by
          rw [eq_div_iff hne, ← S.prod_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]; ring
        have hcF : (S.x i0 * S.x0)⁻¹ ∈ F' := by rw [hc]; exact inv_mem (div_mem hπF hp)
        exact sub_mem (mul_mem (integral_C hcF) (mul_mem (integral_X _ _) (integral_X _ _))) (one_mem _)
      · simp only [Sum.elim_inr]
        have hp : (∏ j, S.x j) ∈ F' := prod_mem fun j _ => hgrdF (Sum.inl j) (fun h => Sum.inl_ne_inr h)
        have hne : (∏ j, S.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
        have hx0F : S.x0 ∈ F' := by
          rw [show S.x0 = algebraMap k Ω S.π / ∏ j, S.x j by rw [eq_div_iff hne]; exact S.prod_eq]
          exact div_mem hπF hp
        exact sub_mem (integral_X _ _) (integral_C hx0F)
  have hX'1 : ∀ j, w (X' j) ≤ 1 := by
    intro j
    have e' : X' j = (X' j - b0 j) + b0 j := by ring
    rw [e']; exact (w.map_add _ _).trans (max_le ((hXJ j).le.trans hDa1) (hb01 j))
  have hJp : ∀ y, chartParameterMap N y = MvPolynomial.eval y (Matrix.det (Matrix.of fun m n => MvPolynomial.pderiv n (N m))) := by
    intro y; rw [RingHom.map_det]; rfl
  have hJpI : Matrix.det (Matrix.of fun m n => MvPolynomial.pderiv n (N m)) ∈ chartResidueMap (Fin 3) w.integer := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have h : ∀ m n, MvPolynomial.pderiv n (N m) ∈ chartResidueMap (Fin 3) w.integer := fun m n => pderiv_integral_coeff (hNI m) n
    have t3 : ∀ a b c d e f : Fin 3, MvPolynomial.pderiv b (N a) * MvPolynomial.pderiv d (N c) *
        MvPolynomial.pderiv f (N e) ∈ chartResidueMap (Fin 3) w.integer := fun a b c d e f => mul_mem (mul_mem (h a b) (h c d)) (h e f)
    exact sub_mem (add_mem (add_mem (sub_mem (sub_mem (t3 0 0 1 1 2 2) (t3 0 0 1 2 2 1)) (t3 0 1 1 0 2 2))
      (t3 0 1 1 2 2 0)) (t3 0 2 1 0 2 1)) (t3 0 2 1 1 2 0)
  have hJX : chartParameterMap N X' ≠ 0 := by
    intro h0'
    have hlt := valuation_eval_sub_lt w hJpI hX'1 hb01 hDa0 hXJ
    rw [← hJp, ← hJp, h0', zero_sub, Valuation.map_neg, hwJ] at hlt
    exact lt_irrefl _ hlt
  have hJU' : chartParameterMap U ![w₀, θ₀, x0'] ≠ 0 := by
    intro h0'
    apply hJX
    rw [hNd]
    refine (det_jacobian_aeval_three U (S.parameter i) S.x0 (S.valuation i) μ X').trans ?_
    rw [show (![S.parameter i + S.valuation i * X' 0, X' 1, S.x0 + μ * X' 2] : Fin 3 → Ω) = ![w₀, θ₀, x0'] from rfl, h0', mul_zero]
  have hsep : ∀ j, IsSeparable F' (![w₀, θ₀, x0'] j) := fun j =>
    jacobian_ne_zero_of_separable F' U ![w₀, θ₀, x0'] (fun m dd => integral_coeff (hUF m) dd) hYabs hJU' j
  obtain ⟨c3, Lp, hc3F, hLp, hLpv, hc3⟩ : ∃ (c3 : Ω) (Lp : MvPolynomial (Fin 2) Ω), c3 ∈ F' ∧
      Lp ∈ chartResidueMap (Fin 2) F'.toSubalgebra.toSubring ∧
      (∀ y : Fin 2 → Ω, Sum.elim (fun _ => y 0 ≠ 0) (fun _ => True) i → MvPolynomial.eval y Lp ≠ 0) ∧
      (∀ y : Fin 2 → Ω, Sum.elim (fun _ => y 0 ≠ 0) (fun _ => True) i →
        centerCoordinateAt S i (y 0) = c3 * (MvPolynomial.eval y Lp)⁻¹) := by
    rcases i with i0 | i0
    · have hp : (∏ j ∈ Finset.univ.erase i0, S.x j) ∈ F' := prod_mem fun j hj =>
        hgrdF (Sum.inl j) (fun h => (Finset.ne_of_mem_erase hj) (Sum.inl_injective h))
      have hne : (∏ j ∈ Finset.univ.erase i0, S.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
      have hc : S.x i0 * S.x0 = algebraMap k Ω S.π / ∏ j ∈ Finset.univ.erase i0, S.x j := by
        rw [eq_div_iff hne, ← S.prod_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]; ring
      refine ⟨S.x i0 * S.x0, MvPolynomial.X 0, by rw [hc]; exact div_mem hπF hp, integral_X _ _,
        fun y hy => by simpa using hy, fun y hy => ?_⟩
      have h := (hx0At (y 0) _ hy).2 rfl
      simp only [Sum.elim_inl] at h
      rw [← h, MvPolynomial.eval_X, div_eq_mul_inv]
    · refine ⟨S.x0, 1, ?_, one_mem _, fun y _ => by simp, fun y _ => ?_⟩
      · have hp : (∏ j, S.x j) ∈ F' := prod_mem fun j _ => hgrdF (Sum.inl j) (fun h => Sum.inl_ne_inr h)
        have hne : (∏ j, S.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
        rw [show S.x0 = algebraMap k Ω S.π / ∏ j, S.x j by rw [eq_div_iff hne]; exact S.prod_eq]
        exact div_mem hπF hp
      · simp; rfl
  let F3 : Fin 3 → MvPolynomial (Fin 3) Ω := fun m =>
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c3 * MvPolynomial.X 2] (U m)
  choose M hM using fun m => exists_valuation_bound (F3 m)
  let V : Fin 3 → MvPolynomial (Fin 2) Ω := fun m => chartHom (M m) Lp (F3 m)
  have hVF : ∀ m dd, (V m).coeff dd ∈ F' := by
    intro m dd
    refine integral_coeff (ringHom_apply_mem (M m) hLp (fun n => integral_coeff (aeval_mem_of_integral_coeff (fun j => ?_) (hUF m)) n)) dd
    fin_cases j
    · exact integral_X _ _
    · exact integral_X _ _
    · exact mul_mem (integral_C hc3F) (integral_X _ _)
  have hVe : ∀ (y : Fin 2 → Ω) m, Sum.elim (fun _ => y 0 ≠ 0) (fun _ => True) i →
      MvPolynomial.eval y (V m) = MvPolynomial.eval y Lp ^ M m *
        MvPolynomial.eval ![y 0, y 1, centerCoordinateAt S i (y 0)] (U m) := by
    intro y m hy
    rw [eval_ringHom_apply _ _ _ (hM m) y (hLpv y hy), hc3 y hy]
    congr 1
    simp only [F3]; rw [eval_aeval_three_variables]
    have hv : (fun n => MvPolynomial.eval ![y 0, y 1, (MvPolynomial.eval y Lp)⁻¹]
        ((![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c3 * MvPolynomial.X 2] : Fin 3 → MvPolynomial (Fin 3) Ω) n)) =
        ![y 0, y 1, c3 * (MvPolynomial.eval y Lp)⁻¹] := by
      funext n; fin_cases n <;> simp
    rw [hv]
  have hconj : ∀ u' v' : Ω, (∀ P2 : MvPolynomial (Fin 2) Ω, (∀ dd, P2.coeff dd ∈ F') →
        MvPolynomial.eval ![w₀, θ₀] P2 = 0 → MvPolynomial.eval ![u', v'] P2 = 0) →
      w (u' - w₀) < w (S.valuation i) * w (d i a) → w (v' - θ₀) < w (S.valuation i) * w (d i a) → u' = w₀ ∧ v' = θ₀ := by
    intro u' v' hrel h0' h1'
    have hut : w (u' - S.parameter i) < w (S.valuation i) * w (d i a) := by
      have e' : u' - S.parameter i = (u' - w₀) + -(S.parameter i - w₀) := by ring
      rw [e']; exact lt_of_le_of_lt (w.map_add _ _) (max_lt h0' (by rw [Valuation.map_neg]; exact hdw1))
    have hut' : w (u' - S.parameter i) < w (S.valuation i) := lt_of_lt_of_le hut (mul_le_of_le_one_right' hDa1)
    have hu'ne : Sum.elim (fun _ => (![u', v'] : Fin 2 → Ω) 0 ≠ 0) (fun _ => True) i := by
      rcases i with i0 | i0
      · show u' ≠ 0
        intro hu; rw [hu, zero_sub, Valuation.map_neg] at hut'
        exact lt_irrefl _ hut'
      · trivial
    have hU' : ∀ m, MvPolynomial.eval ![u', v', centerCoordinateAt S i u'] (U m) = 0 := by
      intro m
      have h1 := hVe ![w₀, θ₀] m hw₀ne
      have h2 := hVe ![u', v'] m hu'ne
      have hV0 : MvPolynomial.eval ![w₀, θ₀] (V m) = 0 := by
        rw [h1]
        have : (![(![w₀, θ₀] : Fin 2 → Ω) 0, (![w₀, θ₀] : Fin 2 → Ω) 1, centerCoordinateAt S i ((![w₀, θ₀] : Fin 2 → Ω) 0)] : Fin 3 → Ω) =
            ![w₀, θ₀, x0'] := by rw [hx0']; rfl
        rw [this, hYabs m, mul_zero]
      have h3 := hrel (V m) (hVF m) hV0
      rw [h2] at h3
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (hLpv _ hu'ne))
    set Z' := centerCoordinateAt S i u' with hZ'
    let y'' : Fin 3 → Ω := ![(u' - S.parameter i) / S.valuation i, v', (Z' - S.x0) / μ]
    have hgy : (![S.parameter i + S.valuation i * y'' 0, y'' 1, S.x0 + μ * y'' 2] : Fin 3 → Ω) = ![u', v', Z'] := by
      funext n; fin_cases n
      · show S.parameter i + S.valuation i * ((u' - S.parameter i) / S.valuation i) = u'; field_simp; ring
      · rfl
      · show S.x0 + μ * ((Z' - S.x0) / μ) = Z'; field_simp; ring
    have hNy : ∀ m, MvPolynomial.eval y'' (N m) = 0 := fun m => by rw [hevN, hgy]; exact hU' m
    have hd0 : w (y'' 0 - b0 0) < w (d i a) := by
      show w ((u' - S.parameter i) / S.valuation i - 0) < _
      rw [sub_zero, map_div₀, div_lt_iff₀ hwν0, mul_comm]; exact hut
    have hd1 : w (y'' 1 - b0 1) < w (d i a) := by
      show w (v' - θ) < _
      have e' : v' - θ = (v' - θ₀) + (X' 1 - θ) := by rw [hθ₀d]; ring
      rw [e']
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_lt_of_le h1' (mul_le_of_le_one_left' hν1)) hX1)
    have hd2 : w (y'' 2 - b0 2) < w (d i a) := by
      show w ((Z' - S.x0) / μ - 0) < _
      rw [sub_zero]
      have hZe := (hx0At u' Z' hu'ne).1 hZ'
      rcases i with i0 | i0
      · simp only [Sum.elim_inl] at hcase hZe
        obtain ⟨hν, hμ, -⟩ := hcase
        have hu0 : u' ≠ 0 := hu'ne
        have hx00 : S.x0 ≠ 0 := by rw [← hμ]; exact hμ0
        have hwu : w u' = w (S.valuation (Sum.inl i0)) := by
          have := Valuation.map_eq_of_sub_lt w (show w (u' - S.parameter (Sum.inl i0)) < w (S.parameter (Sum.inl i0)) from hut')
          exact this
        have e' : (Z' - S.x0) / μ = -((u' - S.parameter (Sum.inl i0)) / u') := by
          rw [hZe, hμ]; field_simp; have : S.parameter (Sum.inl i0) = S.x i0 := rfl; rw [this]; ring
        rw [e', Valuation.map_neg, map_div₀, hwu, div_lt_iff₀ hwν0, mul_comm]; exact hut
      · simp only [Sum.elim_inr] at hZe
        rw [hZe, sub_self, zero_div, map_zero]; exact hDa0
    have hyX := huniq y'' hNy (fun j => by fin_cases j; exacts [hd0, hd1, hd2])
    have e0 : (u' - S.parameter i) / S.valuation i = X' 0 := congrFun hyX 0
    have e1 : v' = X' 1 := congrFun hyX 1
    refine ⟨?_, e1⟩
    rw [hw₀d, ← e0]; field_simp; ring
  have hw₀1 : w w₀ ≤ 1 := by
    rw [hw₀d]; exact (w.map_add _ _).trans (max_le (ht1 i) (by rw [map_mul]; exact mul_le_one' hν1 (hX'1 0)))
  have hρ1 : w (S.valuation i) * w (d i a) ≤ 1 := mul_le_one' hν1 hDa1
  obtain ⟨q, f, hCf, hFar, hm1, hm2⟩ := hF F' w₀ θ₀ (w (S.valuation i) * w (d i a)) hground (hsep 0) (hsep 1) hw₀1
    (hX'1 1) hρ1 hconj
  obtain ⟨D, -, hD0, hDc⟩ := exists_clear_denominators (grading S i T) f hCf
  obtain ⟨γ, hγ0, hγ⟩ := scaled_polynomial_eq (w := w) (grading S i T) (Polynomial.C D * f)
    (fun n => by rw [Polynomial.coeff_C_mul]; exact hDc n)
  have hγ0' : algebraMap k Ω γ ≠ 0 := (map_ne_zero (algebraMap k Ω)).2 hγ0
  have hQR : h0 ∈ S.R := by rw [hR]; exact le_center _ hh0
  have hσ : ∀ σ : S.R →ₐ[valuationRing k w] Ω, (∀ j (g : S.R), (g : Ω) = S.parameter j → σ g = Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some j)) →
      (∀ g : S.R, (g : Ω) = θ → σ g = θ₀) → ∀ g : S.R, (g : Ω) = a → σ g = z := by
    intro σ hσt hσθ g' hg'
    have htxR : ∀ o, translatedCoordinate S o ∈ S.R := fun o => by rcases o with _ | j; exacts [hx0R, ht j]
    let sR : Option S.Index → S.R := fun o => ⟨translatedCoordinate S o, htxR o⟩
    let θR : S.R := ⟨θ, hθR⟩
    have hxR : ∀ j, S.x j ∈ S.R := fun j => ht (Sum.inl j)
    have hprodR : (⟨S.x0, hx0R⟩ : S.R) * ∏ j, (⟨S.x j, hxR j⟩ : S.R) =
        algebraMap (valuationRing k w) S.R ⟨S.π, S.pi_lt.le⟩ := Subtype.ext (by push_cast; exact S.prod_eq)
    have hσx : ∀ j, σ ⟨S.x j, hxR j⟩ = Function.update S.parameter i w₀ (Sum.inl j) := fun j => hσt (Sum.inl j) _ rfl
    have h := congrArg σ hprodR
    rw [map_mul, map_prod, AlgHom.commutes] at h
    simp only [hσx] at h
    change σ ⟨S.x0, hx0R⟩ * _ = algebraMap k Ω S.π at h
    have hσx0 : σ ⟨S.x0, hx0R⟩ = centerCoordinateAt S i w₀ := by
      rcases i with i0 | i0
      · have hu : ∀ j, Function.update S.parameter (Sum.inl i0) w₀ (Sum.inl j) = Function.update S.x i0 w₀ j := by
          intro j; by_cases hj : j = i0
          · subst hj; simp
          · rw [Function.update_of_ne (fun h' => hj (Sum.inl_injective h')), Function.update_of_ne hj]; rfl
        simp only [hu] at h
        rw [Finset.prod_update_of_mem (Finset.mem_univ i0), Finset.sdiff_singleton_eq_erase] at h
        have hne : w₀ * ∏ j ∈ Finset.univ.erase i0, S.x j ≠ 0 :=
          mul_ne_zero hw₀ne (Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j)
        show _ = algebraMap k Ω S.π / (w₀ * ∏ j ∈ Finset.univ.erase i0, S.x j)
        rw [eq_div_iff hne]; exact h
      · have hu : ∀ j, Function.update S.parameter (Sum.inr i0) w₀ (Sum.inl j) = S.x j := fun j =>
          Function.update_of_ne Sum.inl_ne_inr _ _
        simp only [hu] at h
        have hne : (∏ j, S.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
        show _ = S.x0
        have h2 : S.x0 * ∏ j, S.x j = algebraMap k Ω S.π := S.prod_eq
        exact mul_right_cancel₀ hne (h.trans h2.symm)
    have hs : ∀ o, σ (sR o) = Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ o := by
      intro o; rcases o with _ | j
      · exact hσx0
      · exact hσt j _ rfl
    have hev := algebraMap_eval_comp σ sR θR (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀) θ₀ hs (hσθ θR rfl)
    have hco : ∀ H, ((chartCenterMap sR θR H : S.R) : Ω) = (specialization H (translatedCoordinate S)).eval θ := fun H => coe_eval_comp sR θR H
    have hgq : g' * chartCenterMap sR θR Q = chartCenterMap sR θR P := Subtype.ext (by
      rw [Subalgebra.coe_mul, hco, hco, hg', ← hP, ← hQ]; exact haQ)
    have hinv : chartCenterMap sR θR Q * ⟨h0⁻¹, inv_mem_of_change S hQR hh1⟩ = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hco, ← hQ]; exact mul_inv_cancel₀ hh00)
    have hQu : (specialization Q (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ ≠ 0 := by
      have h3 := congrArg σ hinv
      rw [map_mul, map_one, hev] at h3
      exact left_ne_zero_of_mul_eq_one h3
    have h4 := congrArg σ hgq
    rw [map_mul, hev, hev] at h4
    change σ g' * (specialization Q (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ = (specialization P (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)).eval θ₀ at h4
    rw [hPQ] at h4
    exact mul_right_cancel₀ hQu h4
  refine ⟨w₀, θ₀, q, Polynomial.C (algebraMap k Ω γ) * (Polynomial.C D * f), c1, c2, hDa1, hdw1, hdw2, hσ,
    fun n => by rw [Polynomial.coeff_C_mul]; exact hγ n, mul_far_root_eq (mul_far_root_eq hFar hD0) hγ0', ?_, ?_⟩
  · rw [← sup_adjoin_simple_eq]; exact hm1
  · rw [← sup_adjoin_simple_eq]; exact hm2

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange

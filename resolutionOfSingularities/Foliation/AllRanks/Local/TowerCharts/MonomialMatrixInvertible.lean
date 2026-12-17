import Foliation.AllRanks.Local.TowerCharts.FactorialChartRing

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] (a : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

noncomputable def xPrimeUnit (hA : C.MonomialCondition) (i : Fin C.r) : Eˣ := Units.mk0 (C.xPrimeE i) (xPrimeE_ne_zero hA i)

noncomputable def xUnit (hA : C.MonomialCondition) (j : Fin C.r) : Eˣ := Units.mk0 (C.x j) (hA.1 j).2

theorem laurentMonomial_eq_prod_xPrimeUnit (hA : C.MonomialCondition) (b : Fin C.r → ℤ) : C.laurentMonomial b = ((∏ i, xPrimeUnit hA i ^ b i : Eˣ) : E) := by
  simp [RationalChart.laurentMonomial, xPrimeUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val, RationalChart.xPrimeE]

theorem monomial_eq_laurentMonomial (b : Fin C.r → ℕ) : C.monomial b = C.laurentMonomial (fun i => (b i : ℤ)) := by
  simp [RationalChart.monomial, RationalChart.laurentMonomial]

theorem laurentMonomial_add (hA : C.MonomialCondition) (a b : Fin C.r → ℤ) : C.laurentMonomial (a + b) = C.laurentMonomial a * C.laurentMonomial b := by
  rw [laurentMonomial_eq_prod_xPrimeUnit hA, laurentMonomial_eq_prod_xPrimeUnit hA, laurentMonomial_eq_prod_xPrimeUnit hA, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; ext i; simp [zpow_add]

theorem monomial_add (a b : Fin C.r → ℕ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [RationalChart.monomial, ← Finset.prod_mul_distrib, Pi.add_apply, pow_add]

theorem monomial_mem_R (b : Fin C.r → ℕ) : C.monomial b ∈ C.R :=
  Subalgebra.prod_mem _ (fun j _ => Subalgebra.pow_mem _ (C.monomialParam j).2 _)

theorem xPrimeUnit_zpow_chartRootOrder (hA : C.MonomialCondition) (i : Fin C.r) : xPrimeUnit hA i ^ (C.chartRootOrder : ℤ) = ∏ j, xUnit hA j ^ C.monomialExponent i j := by
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val, Units.coe_prod, xPrimeUnit, xUnit, Units.val_mk0, zpow_natCast]
  exact hA.2.2.1 i

theorem prod_xPrimeUnit_zpow_zpow_chartRootOrder (hA : C.MonomialCondition) (β : Fin C.r → ℤ) :
    (∏ i, xPrimeUnit hA i ^ β i) ^ (C.chartRootOrder : ℤ) = ∏ j, xUnit hA j ^ (∑ i, β i * C.monomialExponent i j) := by
  rw [← Finset.prod_zpow]
  have h1 : ∀ i, (xPrimeUnit hA i ^ β i) ^ (C.chartRootOrder : ℤ) = ∏ j, xUnit hA j ^ (β i * C.monomialExponent i j) := by
    intro i
    rw [← zpow_mul, mul_comm, zpow_mul, xPrimeUnit_zpow_chartRootOrder hA i, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_mul, mul_comm]
  simp only [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact prod_zpow_eq_zpow_sum _ _ _

theorem norm_eps_of_isUnit (hCh : C.IsChart) (w : C.R) (hw : IsUnit w) : ‖C.toAmbient w‖ = 1 :=
  le_antisymm (hCh.norm_toAmbient_le_one w) (not_lt.1 fun h => ((hCh.not_isUnit_iff_norm_toAmbient_lt_one w).2 h) hw)

theorem sum_lat_eq_of_monomial_eq_unit_mul (hCh : C.IsChart) (hA : C.MonomialCondition) {a b : Fin C.r → ℕ} {w : C.R} (hw : IsUnit w)
    (h : C.monomial a = (w : E) * C.monomial b) : ∑ i, (a i : ℝ) * C.valuationXPrime i = ∑ i, (b i : ℝ) * C.valuationXPrime i := by
  have hR : (∏ i, C.monomialParam i ^ a i : C.R) = w * ∏ i, C.monomialParam i ^ b i := by
    apply Subtype.ext
    simpa [RationalChart.monomial] using h
  have hn := congrArg (fun t => ‖C.toAmbient t‖) hR
  simp only [map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, norm_eps_of_isUnit hCh w hw, one_mul] at hn
  have ha : ∀ j, 0 < ‖C.toAmbient (C.monomialParam j)‖ := fun j => norm_pos_iff.2 (hA.2.2.2.1 j)
  have hlog := congrArg Real.log hn
  rw [Real.log_prod (fun j _ => (pow_pos (ha j) _).ne'), Real.log_prod (fun j _ => (pow_pos (ha j) _).ne')] at hlog
  simp only [Real.log_pow] at hlog
  have hlat : ∀ j, Real.log ‖C.toAmbient (C.monomialParam j)‖ = - C.valuationXPrime j := fun j => by
    simp [RationalChart.valuationXPrime, Curves.Local.Derivations.addValReal]
  simp only [hlat] at hlog
  have e1 : ∑ i, (a i : ℝ) * C.valuationXPrime i = - ∑ i, (a i : ℝ) * -C.valuationXPrime i := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  have e2 : ∑ i, (b i : ℝ) * C.valuationXPrime i = - ∑ i, (b i : ℝ) * -C.valuationXPrime i := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  rw [e1, e2, hlog]

theorem det_qx_ne_zero (hCh : C.IsChart) (hA : C.MonomialCondition) : (Matrix.of C.monomialExponent).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hcj : ∀ j, ∑ i, c i * C.monomialExponent i j = 0 := fun j => by
    have := congrFun hc j
    simpa [Matrix.vecMul, dotProduct] using this
  have hone : (∏ i, xPrimeUnit hA i ^ c i) ^ (C.chartRootOrder : ℤ) = 1 := by
    rw [prod_xPrimeUnit_zpow_zpow_chartRootOrder hA c]; simp [hcj]

  let g : Fin C.r → ℤ := fun i => (C.chartRootOrder : ℤ) * c i
  let gp : Fin C.r → ℕ := fun i => (g i).toNat
  let gm : Fin C.r → ℕ := fun i => (-g i).toNat
  have hgz : ∀ i, g i = (gp i : ℤ) - (gm i : ℤ) := fun i => by simp only [gp, gm]; omega
  have hU : (∏ i, xPrimeUnit hA i ^ (gp i : ℤ)) = ∏ i, xPrimeUnit hA i ^ (gm i : ℤ) := by
    have h2 : (∏ i, xPrimeUnit hA i ^ g i) = 1 := by
      rw [← hone, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← zpow_mul, mul_comm]
    rw [← mul_inv_eq_one, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← h2]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hgz i, zpow_sub]
  have hE : C.monomial gp = ((1 : C.R) : E) * C.monomial gm := by
    rw [monomial_eq_laurentMonomial, monomial_eq_laurentMonomial, laurentMonomial_eq_prod_xPrimeUnit hA, laurentMonomial_eq_prod_xPrimeUnit hA, hU]; simp
  have hsum := sum_lat_eq_of_monomial_eq_unit_mul hCh hA isUnit_one hE
  have hli := hA.2.2.2.2.2.1
  have hg : ∑ i, g i • C.valuationXPrime i = 0 := by
    have : ∀ i, g i • C.valuationXPrime i = (gp i : ℝ) * C.valuationXPrime i - (gm i : ℝ) * C.valuationXPrime i := fun i => by
      rw [zsmul_eq_mul, hgz i]; push_cast; ring
    simp only [this, Finset.sum_sub_distrib, hsum, sub_self]
  have hg0 := Fintype.linearIndependent_iff.1 hli g hg
  apply hc0
  ext i
  have := hg0 i
  simp only [g] at this
  have hmp : (C.chartRootOrder : ℤ) ≠ 0 := by exact_mod_cast (chartRootOrder_pos hA).ne'
  simpa [(chartRootOrder_pos hA).ne'] using this

theorem xUnit_zpow_det (hA : C.MonomialCondition) (j : Fin C.r) :
    xUnit hA j ^ (Matrix.of C.monomialExponent).det = (∏ i, xPrimeUnit hA i ^ (Matrix.of C.monomialExponent).adjugate j i) ^ (C.chartRootOrder : ℤ) := by
  classical
  rw [prod_xPrimeUnit_zpow_zpow_chartRootOrder hA]
  have hadj : ∀ l, ∑ i, (Matrix.of C.monomialExponent).adjugate j i * C.monomialExponent i l = if l = j then (Matrix.of C.monomialExponent).det else 0 := by
    intro l
    have := congrFun (congrFun (Matrix.adjugate_mul (Matrix.of C.monomialExponent)) j) l
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.of_apply] at this
    rw [this]
    by_cases h : l = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [hadj]
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem exists_x_pow_eq_laurentMonomial (hCh : C.IsChart) (hA : C.MonomialCondition) (j : Fin C.r) :
    ∃ N : ℕ, 0 < N ∧ ∃ e : Fin C.r → ℤ, C.x j ^ N = C.laurentMonomial e := by
  set dt := (Matrix.of C.monomialExponent).det with hdt
  have hd0 : dt ≠ 0 := det_qx_ne_zero hCh hA
  let s : ℤ := if 0 ≤ dt then 1 else -1
  have hs : ((dt.natAbs : ℕ) : ℤ) = s * dt := by
    simp only [s]; split_ifs with h
    · rw [one_mul]; exact Int.natAbs_of_nonneg h
    · rw [neg_one_mul]; exact Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.1 h))
  refine ⟨dt.natAbs, Int.natAbs_pos.2 hd0, fun i => s * ((C.chartRootOrder : ℤ) * (Matrix.of C.monomialExponent).adjugate j i), ?_⟩
  have hU : xUnit hA j ^ ((dt.natAbs : ℕ) : ℤ) =
      ∏ i, xPrimeUnit hA i ^ (s * ((C.chartRootOrder : ℤ) * (Matrix.of C.monomialExponent).adjugate j i)) := by
    rw [hs, mul_comm s, zpow_mul, hdt, xUnit_zpow_det hA j, ← zpow_mul, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_mul]; congr 1; ring
  rw [laurentMonomial_eq_prod_xPrimeUnit hA, ← hU, Units.val_zpow_eq_zpow_val, zpow_natCast]
  rfl

theorem isUnitMulMonomial_mul {z z' : E} (h : C.IsUnitMulMonomial z) (h' : C.IsUnitMulMonomial z') : C.IsUnitMulMonomial (z * z') := by
  obtain ⟨w, hw, b, rfl⟩ := h
  obtain ⟨w', hw', b', rfl⟩ := h'
  refine ⟨w * w', hw.mul hw', b + b', ?_⟩
  rw [monomial_add]; push_cast; ring

theorem isUnitMulMonomial_pow {z : E} (h : C.IsUnitMulMonomial z) (N : ℕ) : C.IsUnitMulMonomial (z ^ N) := by
  induction N with
  | zero => exact ⟨1, isUnit_one, 0, by simp [RationalChart.monomial]⟩
  | succ N ih => rw [pow_succ]; exact isUnitMulMonomial_mul ih h

theorem isUnitMulMonomial_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, C.IsUnitMulMonomial (f i)) :
    C.IsUnitMulMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, isUnit_one, 0, by simp [RationalChart.monomial]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitMulMonomial_mul (h i (Finset.mem_insert_self i s)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem isUnitMulMonomial_ne_zero (hA : C.MonomialCondition) {z : E} (h : C.IsUnitMulMonomial z) : z ≠ 0 := by
  obtain ⟨w, hw, b, rfl⟩ := h
  refine mul_ne_zero (fun h0 => hw.ne_zero (Subtype.ext h0)) ?_
  rw [monomial_eq_laurentMonomial]; exact laurentMonomial_ne_zero hA _

theorem isUnitMulMonomial_mem_R {z : E} (h : C.IsUnitMulMonomial z) : z ∈ C.R := by
  obtain ⟨w, -, b, rfl⟩ := h
  exact C.R.mul_mem w.2 (monomial_mem_R b)

theorem mem_A_of_x_eq_div [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (j : Fin C.r) {f g : E}
    (hfg : C.x j = f / g) (hfi : IsIntegral D.A f) (hgA : g ∈ D.A) (hg0 : g ≠ 0) (hgU : C.IsUnitMulMonomial g) :
    f ∈ D.A ∧ C.IsUnitMulMonomial f := by
  obtain ⟨hCh, hA, -, -, -⟩ := hR
  have hfe : f = C.x j * g := by rw [hfg, div_mul_cancel₀ _ hg0]
  have hfK : f ∈ D.K := by rw [hfe]; exact D.K.mul_mem (hA.1 j).1 (hV.A_subset_K hgA)
  have hfA : f ∈ D.A := mem_A_of_mem_K_of_isIntegral hV hfK hfi
  refine ⟨hfA, ?_⟩
  obtain ⟨N, hN, e, he⟩ := exists_x_pow_eq_laurentMonomial hCh hA j
  obtain ⟨w, hw, b, hgb⟩ := hgU
  have hpow : f ^ N = ((w ^ N : C.R) : E) * C.laurentMonomial (e + fun i => (N : ℤ) * b i) := by
    rw [hfe, mul_pow, he, hgb, mul_pow, laurentMonomial_add hA, monomial_eq_laurentMonomial]
    have : C.laurentMonomial (fun i => (b i : ℤ)) ^ N = C.laurentMonomial (fun i => (N : ℤ) * b i) := by
      rw [laurentMonomial_eq_prod_xPrimeUnit hA, laurentMonomial_eq_prod_xPrimeUnit hA, ← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
      congr 2; ext i; rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [this]; push_cast; ring
  obtain ⟨b', -, w', hw', hfb⟩ := isUnitMulMonomial_of_pow_eq_unit_mul_monomial hCh.isHenselizationAtOrigin hA (A_le_R_of_isChart hCh hfA) hN (hw.pow N) _ hpow
  exact ⟨w', hw', b', hfb⟩

theorem exists_x_eq_div_isUnitMulMonomial [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (j : Fin C.r) :
    ∃ f g : E, C.x j = f / g ∧ f ∈ D.A ∧ C.IsUnitMulMonomial f ∧ g ∈ D.A ∧ g ≠ 0 ∧ C.IsUnitMulMonomial g := by
  obtain ⟨f, g, hfg, -, hfi, hgA, hg0, hgU⟩ := hR.2.2.2.1.1 j
  obtain ⟨hfA, hfU⟩ := mem_A_of_x_eq_div hV hR j hfg hfi hgA hg0 hgU
  exact ⟨f, g, hfg, hfA, hfU, hgA, hg0, hgU⟩

theorem exists_isUnitMulMonomial_mul_laurentMonomial_isIntegral [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (β : Fin C.r → ℤ) :
    ∃ Q ∈ D.A, Q ≠ 0 ∧ C.IsUnitMulMonomial Q ∧ IsIntegral D.A (Q * C.laurentMonomial β) := by
  have hA := hR.2.1
  choose f g hfg hfA hfU hgA hg0 hgU using exists_x_eq_div_isUnitMulMonomial hV hR
  have hf0 : ∀ j, f j ≠ 0 := fun j => isUnitMulMonomial_ne_zero hA (hfU j)
  let Ej : Fin C.r → ℤ := fun j => ∑ i, β i * C.monomialExponent i j
  let Q : E := ∏ j, (f j * g j) ^ (Ej j).natAbs
  have hQA : Q ∈ D.A := Subalgebra.prod_mem _ (fun j _ => Subalgebra.pow_mem _ (D.A.mul_mem (hfA j) (hgA j)) _)
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (mul_ne_zero (hf0 j) (hg0 j)))
  have hQU : C.IsUnitMulMonomial Q := isUnitMulMonomial_prod _ _ (fun j _ => isUnitMulMonomial_pow (isUnitMulMonomial_mul (hfU j) (hgU j)) _)
  refine ⟨Q, hQA, hQ0, hQU, ?_⟩

  let fU : Fin C.r → Eˣ := fun j => Units.mk0 (f j) (hf0 j)
  let gU : Fin C.r → Eˣ := fun j => Units.mk0 (g j) (hg0 j)
  have hxU : ∀ j, xUnit hA j = fU j * (gU j)⁻¹ := fun j => Units.ext (by
    simp [xUnit, fU, gU, hfg j, div_eq_mul_inv])
  have hxm : C.laurentMonomial β ^ C.chartRootOrder = ∏ j, (f j / g j) ^ Ej j := by
    rw [laurentMonomial_eq_prod_xPrimeUnit hA, ← Units.val_pow_eq_pow_val, ← zpow_natCast, prod_xPrimeUnit_zpow_zpow_chartRootOrder hA β]
    simp only [hxU, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, fU, gU,
      Units.val_mk0, div_eq_mul_inv]
    rfl
  have key_pow : ∀ (a b : E), a ≠ 0 → b ≠ 0 → ∀ e : ℤ,
      (a * b) ^ e.natAbs * (a / b) ^ e = a ^ ((e.natAbs : ℤ) + e).toNat * b ^ ((e.natAbs : ℤ) - e).toNat := by
    intro a b ha hb e
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · have h1 : ((((m : ℤ)).natAbs : ℤ) + (m : ℤ)).toNat = m + m := by omega
      have h2 : ((((m : ℤ)).natAbs : ℤ) - (m : ℤ)).toNat = 0 := by omega
      rw [h1, h2, Int.natAbs_natCast, zpow_natCast, ← mul_pow, show a * b * (a / b) = a * a by field_simp,
        mul_pow, ← pow_add, pow_zero, mul_one]
    · have h1 : (((-(m : ℤ)).natAbs : ℤ) + -(m : ℤ)).toNat = 0 := by omega
      have h2 : (((-(m : ℤ)).natAbs : ℤ) - -(m : ℤ)).toNat = m + m := by omega
      rw [h1, h2, Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_div, ← mul_pow,
        show a * b * (b / a) = b * b by field_simp, mul_pow, ← pow_add, pow_zero, one_mul]
  have hT : Q * C.laurentMonomial β ^ C.chartRootOrder =
      ∏ j, f j ^ (((Ej j).natAbs : ℤ) + Ej j).toNat * g j ^ (((Ej j).natAbs : ℤ) - Ej j).toNat := by
    rw [hxm]
    simp only [Q, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => key_pow _ _ (hf0 j) (hg0 j) _)
  have hTA : Q * C.laurentMonomial β ^ C.chartRootOrder ∈ D.A := by
    rw [hT]
    exact Subalgebra.prod_mem _ (fun j _ => D.A.mul_mem (Subalgebra.pow_mem _ (hfA j) _)
      (Subalgebra.pow_mem _ (hgA j) _))
  have hmp := chartRootOrder_pos hA
  have hpow : (Q * C.laurentMonomial β) ^ C.chartRootOrder = Q ^ (C.chartRootOrder - 1) * (Q * C.laurentMonomial β ^ C.chartRootOrder) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hmp]
  have hmem : (Q * C.laurentMonomial β) ^ C.chartRootOrder ∈ D.A := by
    rw [hpow]; exact D.A.mul_mem (Subalgebra.pow_mem _ hQA _) hTA
  exact IsIntegral.of_pow hmp (isIntegral_self_of_mem D.A hmem)

end Chart

end Foliation.AllRanks.Local.TowerCharts

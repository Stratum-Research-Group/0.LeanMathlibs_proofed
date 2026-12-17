import Foliation.AllRanks.Local.Slicing.VectorFieldTransportFormulaProof

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Chart

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D)

noncomputable def completionDerivationFun (cmp : C.R →+* ChartCompletion C) (hk : ∀ c ∈ C.κ, c ∈ C.R) (th : Derivation k C.R C.R)
    (f : ChartCompletion C) : ChartCompletion C :=
  fun n => coeff n (cmp (th (truncationEval C hk (n.degree + 2) f)))

variable {C}

section ExtT

variable {cmp : C.R →+* ChartCompletion C} (hk : ∀ c ∈ C.κ, c ∈ C.R) (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hc : IsCompletionMap C cmp)
  (th : Derivation k C.R C.R)

include hH hc in

theorem chartCompletionDerivationFun_approx (z : C.R) (N : ℕ) (f : ChartCompletion C) (hz : cmp z - f ∈ varsIdeal (ChartVars C) C.κ ^ (N + 1)) :
    cmp (th z) - completionDerivationFun C cmp hk th f ∈ varsIdeal (ChartVars C) C.κ ^ N := by
  rw [mem_varsIdeal_pow_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  show coeff n (cmp (th z)) = coeff n (cmp (th (truncationEval C hk (n.degree + 2) f)))
  set L := truncationEval C hk (n.degree + 2) f
  have h1 : cmp (z - L) ∈ varsIdeal (ChartVars C) C.κ ^ (n.degree + 2) := by
    have ht := CodimOne.PowerSeries.sub_truncTotal_mem_pow (n.degree + 2) f
    rw [← varsIdeal_eq_maximalIdeal] at ht
    have hz' := varsIdeal_pow_antitone (show n.degree + 2 ≤ N + 1 by omega) hz
    have e : cmp (z - L) = (cmp z - f) + (f - (truncTotal (n.degree + 2) f : ChartCompletion C)) := by
      rw [map_sub, isCompletionMap_map_truncationEval hc]; ring
    rw [e]; exact add_mem hz' ht
  have h2 := (isCompletionMap_reflects_mem_of_isHenselizationAtOrigin hH hc).1 _ _ h1
  have h3 := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ (th) _ (n.degree + 1) _ h2
  have h4 := chartMaximalIdeal_pow_le_comap_isCompletionMap hc _ h3
  have h5 := (mem_varsIdeal_pow_iff (n.degree + 1) _).mp h4 n (by omega)
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h5
  exact h5

include hc in
theorem truncationEval_approx (N : ℕ) (f : ChartCompletion C) : cmp (truncationEval C hk N f) - f ∈ varsIdeal (ChartVars C) C.κ ^ N := by
  have ht := CodimOne.PowerSeries.sub_truncTotal_mem_pow N f
  rw [← varsIdeal_eq_maximalIdeal] at ht
  rw [isCompletionMap_map_truncationEval hc]
  have := neg_mem ht
  rwa [neg_sub] at this

include hH hc in
theorem chartCompletionDerivationFun_add (f g : ChartCompletion C) :
    completionDerivationFun C cmp hk th (f + g) = completionDerivationFun C cmp hk th f + completionDerivationFun C cmp hk th g := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set Lf := truncationEval C hk (N + 1) f
  set Lg := truncationEval C hk (N + 1) g
  have af := truncationEval_approx hk hc (N + 1) f
  have ag := truncationEval_approx hk hc (N + 1) g
  have hf := chartCompletionDerivationFun_approx hk hH hc th _ N f af
  have hg := chartCompletionDerivationFun_approx hk hH hc th _ N g ag
  have hfg := chartCompletionDerivationFun_approx hk hH hc th (Lf + Lg) N (f + g) (by
    have e : cmp (Lf + Lg) - (f + g) = (cmp Lf - f) + (cmp Lg - g) := by rw [map_add]; ring
    rw [e]; exact add_mem af ag)
  have := sub_mem (add_mem hf hg) hfg
  have e : completionDerivationFun C cmp hk th (f + g) - (completionDerivationFun C cmp hk th f + completionDerivationFun C cmp hk th g) =
      cmp (th Lf) - completionDerivationFun C cmp hk th f + (cmp (th Lg) - completionDerivationFun C cmp hk th g) -
        (cmp (th (Lf + Lg)) - completionDerivationFun C cmp hk th (f + g)) := by
    rw [map_add, map_add]; ring
  rw [e]; exact this

include hH hc in
theorem chartCompletionDerivationFun_smul (c : k) (f : ChartCompletion C) :
    completionDerivationFun C cmp hk th (c • f) = c • completionDerivationFun C cmp hk th f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set a := algebraMap k (ChartCompletion C) c
  set L := truncationEval C hk (N + 1) f
  have af := truncationEval_approx hk hc (N + 1) f
  have hf := chartCompletionDerivationFun_approx hk hH hc th _ N f af
  have hca : cmp (algebraMap k C.R c) = a := isCompletionMap_map_algebraMap hc hk c
  have hcf := chartCompletionDerivationFun_approx hk hH hc th (algebraMap k C.R c * L) N (a * f) (by
    have e : cmp (algebraMap k C.R c * L) - a * f = a * (cmp L - f) := by
      rw [map_mul, hca]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ af)
  have hd : th (algebraMap k C.R c * L) = algebraMap k C.R c * th L := by
    rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
  have := sub_mem (Ideal.mul_mem_left _ a hf) hcf
  have e : completionDerivationFun C cmp hk th (a * f) - a * completionDerivationFun C cmp hk th f =
      a * (cmp (th L) - completionDerivationFun C cmp hk th f) -
        (cmp (th (algebraMap k C.R c * L)) - completionDerivationFun C cmp hk th (a * f)) := by
    rw [hd, map_mul, hca]; ring
  rw [e]; exact this

include hH hc in
theorem chartCompletionDerivationFun_mul (f g : ChartCompletion C) :
    completionDerivationFun C cmp hk th (f * g) = f * completionDerivationFun C cmp hk th g + g * completionDerivationFun C cmp hk th f := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set Lf := truncationEval C hk (N + 1) f
  set Lg := truncationEval C hk (N + 1) g
  have af := truncationEval_approx hk hc (N + 1) f
  have ag := truncationEval_approx hk hc (N + 1) g
  have hf := chartCompletionDerivationFun_approx hk hH hc th _ N f af
  have hg := chartCompletionDerivationFun_approx hk hH hc th _ N g ag
  have hfg := chartCompletionDerivationFun_approx hk hH hc th (Lf * Lg) N (f * g) (by
    have e : cmp (Lf * Lg) - f * g = (cmp Lf - f) * cmp Lg + f * (cmp Lg - g) := by rw [map_mul]; ring
    rw [e]; exact add_mem (Ideal.mul_mem_right _ _ af) (Ideal.mul_mem_left _ _ ag))
  have af' := varsIdeal_pow_antitone (Nat.le_succ N) af
  have ag' := varsIdeal_pow_antitone (Nat.le_succ N) ag
  have hmem := add_mem (add_mem (Ideal.mul_mem_right (cmp (th Lg)) _ af') (Ideal.mul_mem_left _ f hg))
    (add_mem (Ideal.mul_mem_right (cmp (th Lf)) _ ag') (Ideal.mul_mem_left _ g hf))
  have := sub_mem hmem hfg
  have hd : th (Lf * Lg) = Lf * th Lg + Lg * th Lf := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have e : completionDerivationFun C cmp hk th (f * g) - (f * completionDerivationFun C cmp hk th g + g * completionDerivationFun C cmp hk th f) =
      ((cmp Lf - f) * cmp (th Lg) + f * (cmp (th Lg) - completionDerivationFun C cmp hk th g) +
        ((cmp Lg - g) * cmp (th Lf) + g * (cmp (th Lf) - completionDerivationFun C cmp hk th f))) -
        (cmp (th (Lf * Lg)) - completionDerivationFun C cmp hk th (f * g)) := by
    rw [hd, map_add, map_mul, map_mul]; ring
  rw [e]; exact this

variable (C) in

noncomputable def completionDerivation : Derivation k (ChartCompletion C) (ChartCompletion C) :=
  Derivation.mk'
    { toFun := completionDerivationFun C cmp hk th
      map_add' := chartCompletionDerivationFun_add hk hH hc th
      map_smul' := chartCompletionDerivationFun_smul hk hH hc th }
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact chartCompletionDerivationFun_mul hk hH hc th f g)

theorem chartCompletionDerivation_apply (f : ChartCompletion C) : completionDerivation C hk hH hc th f = completionDerivationFun C cmp hk th f := rfl

end ExtT

section ExtT2

variable {cmp : C.R →+* ChartCompletion C} (hk : ∀ c ∈ C.κ, c ∈ C.R) (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hc : IsCompletionMap C cmp)
  (th : Derivation k C.R C.R)

include hH hc in
theorem chartCompletionDerivation_cmp (z : C.R) : completionDerivation C hk hH hc th (cmp z) = cmp (th z) := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have := chartCompletionDerivationFun_approx hk hH hc th z N (cmp z) (by rw [sub_self]; exact Ideal.zero_mem _)
  rw [chartCompletionDerivation_apply]
  have := neg_mem this
  rwa [neg_sub] at this

end ExtT2

end Chart

section Lift

variable {k : Type*} [Field k] {W : Type*} {κ : Type*} [Field κ] [Algebra k κ]

noncomputable def powerSeriesCoeffDerivation (Dh : Derivation k (MvPowerSeries W κ) (MvPowerSeries W κ))
    (f : PowerSeries (MvPowerSeries W κ)) : PowerSeries (MvPowerSeries W κ) :=
  PowerSeries.mk (fun n => Dh (PowerSeries.coeff n f))

variable (Dh : Derivation k (MvPowerSeries W κ) (MvPowerSeries W κ))

theorem coeff_powerSeriesCoeffDerivation (f : PowerSeries (MvPowerSeries W κ)) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesCoeffDerivation Dh f) = Dh (PowerSeries.coeff n f) := by
  simp [powerSeriesCoeffDerivation]

theorem powerSeriesCoeffDerivation_add (f g : PowerSeries (MvPowerSeries W κ)) :
    powerSeriesCoeffDerivation Dh (f + g) = powerSeriesCoeffDerivation Dh f + powerSeriesCoeffDerivation Dh g := by
  refine PowerSeries.ext (fun n => ?_)
  rw [map_add, coeff_powerSeriesCoeffDerivation, coeff_powerSeriesCoeffDerivation, coeff_powerSeriesCoeffDerivation, map_add, map_add]

theorem powerSeriesCoeffDerivation_mul (f g : PowerSeries (MvPowerSeries W κ)) :
    powerSeriesCoeffDerivation Dh (f * g) = f * powerSeriesCoeffDerivation Dh g + g * powerSeriesCoeffDerivation Dh f := by
  rw [mul_comm g (powerSeriesCoeffDerivation Dh f)]
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_powerSeriesCoeffDerivation, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [coeff_powerSeriesCoeffDerivation, coeff_powerSeriesCoeffDerivation, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem powerSeriesCoeffDerivation_C (a : MvPowerSeries W κ) : powerSeriesCoeffDerivation Dh (PowerSeries.C a) = PowerSeries.C (Dh a) := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_powerSeriesCoeffDerivation, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem powerSeriesCoeffDerivation_X : powerSeriesCoeffDerivation Dh (PowerSeries.X : PowerSeries (MvPowerSeries W κ)) = 0 := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_powerSeriesCoeffDerivation, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

variable (cP : PowerSeries (MvPowerSeries W κ))

noncomputable def optionVarDerivationFun (f : MvPowerSeries (Option W) κ) : MvPowerSeries (Option W) κ :=
  (optionEquivLeft W κ).symm (powerSeriesCoeffDerivation Dh (optionEquivLeft W κ f) +
    cP * PowerSeries.derivative (R := MvPowerSeries W κ) (optionEquivLeft W κ f))

theorem optionVarDerivationFun_add (f g : MvPowerSeries (Option W) κ) : optionVarDerivationFun Dh cP (f + g) = optionVarDerivationFun Dh cP f + optionVarDerivationFun Dh cP g := by
  unfold optionVarDerivationFun
  rw [← map_add (optionEquivLeft W κ).symm]
  congr 1
  rw [map_add (optionEquivLeft W κ) f g, powerSeriesCoeffDerivation_add, map_add (PowerSeries.derivative (R := MvPowerSeries W κ))]
  ring

theorem optionVarDerivationFun_mul (f g : MvPowerSeries (Option W) κ) :
    optionVarDerivationFun Dh cP (f * g) = f * optionVarDerivationFun Dh cP g + g * optionVarDerivationFun Dh cP f := by
  simp only [optionVarDerivationFun, map_mul, powerSeriesCoeffDerivation_mul, Derivation.leibniz, smul_eq_mul]
  have e1 : ∀ h, (optionEquivLeft W κ).symm (optionEquivLeft W κ h) = h := fun h => AlgEquiv.symm_apply_apply _ h
  conv_rhs => rw [← e1 f, ← e1 g]
  rw [← map_mul, ← map_mul, ← map_add, e1, e1]
  congr 1; ring

theorem optionVarDerivationFun_C (a : MvPowerSeries W κ) :
    optionVarDerivationFun Dh cP ((optionEquivLeft W κ).symm (PowerSeries.C a)) = (optionEquivLeft W κ).symm (PowerSeries.C (Dh a)) := by
  simp only [optionVarDerivationFun, AlgEquiv.apply_symm_apply, powerSeriesCoeffDerivation_C, PowerSeries.derivative_C, MulZeroClass.mul_zero, add_zero]

theorem optionVarDerivationFun_X_none : optionVarDerivationFun Dh cP (X none) = (optionEquivLeft W κ).symm cP := by
  simp only [optionVarDerivationFun, optionEquivLeft_X_none, powerSeriesCoeffDerivation_X, PowerSeries.derivative_X, _root_.mul_one, zero_add]

theorem optionEquivLeft_symm_C_C (r : κ) : (optionEquivLeft W κ).symm (PowerSeries.C (MvPowerSeries.C r)) = MvPowerSeries.C r := by
  rw [AlgEquiv.symm_apply_eq, optionEquivLeft_C]

theorem optionEquivLeft_symm_C_X (w : W) : (optionEquivLeft W κ).symm (PowerSeries.C (X w)) = X (some w) := by
  rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_some]

theorem optionVarDerivationFun_smul (c : k) (f : MvPowerSeries (Option W) κ) : optionVarDerivationFun Dh cP (c • f) = c • optionVarDerivationFun Dh cP f := by
  have ha : algebraMap k (MvPowerSeries (Option W) κ) c =
      (optionEquivLeft W κ).symm (PowerSeries.C (algebraMap k (MvPowerSeries W κ) c)) := by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, optionEquivLeft_symm_C_C]
  rw [Algebra.smul_def, Algebra.smul_def, optionVarDerivationFun_mul, ha, optionVarDerivationFun_C, Derivation.map_algebraMap, map_zero,
    map_zero, MulZeroClass.mul_zero, add_zero]

noncomputable def optionVarDerivation : Derivation k (MvPowerSeries (Option W) κ) (MvPowerSeries (Option W) κ) :=
  Derivation.mk'
    { toFun := optionVarDerivationFun Dh cP
      map_add' := optionVarDerivationFun_add Dh cP
      map_smul' := optionVarDerivationFun_smul Dh cP }
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact optionVarDerivationFun_mul Dh cP f g)

theorem optionVarDerivation_apply (f : MvPowerSeries (Option W) κ) : optionVarDerivation Dh cP f = optionVarDerivationFun Dh cP f := rfl

end Lift

section Thu

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem incl_eq_optionEquivLeft_symm_C (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) (w : ChartCompletion Q.sliceChart) :
    Q.completionInclusion w = (optionEquivLeft (ChartVars Q.sliceChart) Q.sliceChart.κ).symm (PowerSeries.C w) := by
  set e := optionEquivLeft (ChartVars Q.sliceChart) Q.sliceChart.κ
  let φ2 : ChartCompletion Q.sliceChart →+* SliceCompletionWithVariable Q.sliceChart := (e.symm : PowerSeries (ChartCompletion Q.sliceChart) →ₐ[Q.sliceChart.κ] SliceCompletionWithVariable Q.sliceChart).toRingHom.comp
    (PowerSeries.C (R := ChartCompletion Q.sliceChart))
  have hφ2 : ∀ w, φ2 w = e.symm (PowerSeries.C w) := fun w => rfl
  have hpoly : ∀ p : MvPolynomial (ChartVars Q.sliceChart) Q.sliceChart.κ, Q.completionInclusion (p : ChartCompletion Q.sliceChart) = φ2 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hincl.2.1, hφ2, optionEquivLeft_symm_C_C]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p v hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, hincl.1, hφ2 (X v), optionEquivLeft_symm_C_X]
  have hφc : ∀ (M : ℕ) (x : ChartCompletion Q.sliceChart), x ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ M → φ2 x ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M := by
    intro M x hx
    have h1 : Ideal.map φ2 (varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ) ≤ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
      rw [varsIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [hφ2, optionEquivLeft_symm_C_X]; exact X_mem_varsIdeal _
    have h2 := Ideal.mem_map_of_mem φ2 hx
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono h1 M h2
  rw [← hφ2]
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨M1, hM1⟩ := hincl.2.2 N
  set M := max M1 N
  set t := (truncTotal M w : ChartCompletion Q.sliceChart)
  have ht : w - t ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ M := by
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow M w
    rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  have e1 : Q.completionInclusion w - φ2 w = Q.completionInclusion (w - t) - φ2 (w - t) := by
    rw [map_sub, map_sub, hpoly]; ring
  rw [e1]
  exact sub_mem (hM1 _ (Ideal.pow_le_pow_right (le_max_left _ _) ht))
    (Ideal.pow_le_pow_right (le_max_right _ _) (hφc M _ ht))

theorem logDerivation_prod_pow_mem_span {R : Type*} [CommRing R] [Algebra k R] (th : Derivation k R R) {r : ℕ} (x : Fin r → R)
    (hx : ∀ j, th (x j) ∈ Ideal.span {x j}) (b : Fin r → ℕ) :
    th (∏ j, x j ^ b j) ∈ Ideal.span {∏ j, x j ^ b j} := by
  have hmul : ∀ a c : R, th a ∈ Ideal.span {a} → th c ∈ Ideal.span {c} → th (a * c) ∈ Ideal.span {a * c} := by
    intro a c ha hc
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hc
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hs, ← ht]
    exact Ideal.mem_span_singleton'.mpr ⟨t + s, by ring⟩
  have hpow : ∀ (a : R) (n : ℕ), th a ∈ Ideal.span {a} → th (a ^ n) ∈ Ideal.span {a ^ n} := by
    intro a n ha
    induction n with
    | zero => rw [pow_zero, Derivation.map_one_eq_zero]; exact Ideal.zero_mem _
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih ha
  exact Finset.prod_induction _ (fun y => th y ∈ Ideal.span {y}) hmul
    (by rw [Derivation.map_one_eq_zero]; exact Ideal.zero_mem _) (fun j _ => hpow _ _ (hx j))

set_option maxHeartbeats 1000000 in

theorem exists_logDerivation_transport {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (th : Derivation k Q.sliceChart.R Q.sliceChart.R)
    (hth : ∀ b, th (Q.sliceChart.boundary b) ∈ Ideal.span {Q.sliceChart.boundary b}) :
    ∃ thu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous thu ∧ thu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ z : Q.sliceChart.R, thu (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th z))) := by
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, hβu⟩ := postHolds_components Q hQ
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hH : IsHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars := hRat.1.isHenselizationAtOrigin
  have hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R := hH.1
  set e := optionEquivLeft (ChartVars Q.sliceChart) Q.sliceChart.κ
  set Th' := completionDerivation Q.sliceChart hk hH hcmpH th
  have hTh' : ∀ z, Th' (Q.sliceCompletionMap z) = Q.sliceCompletionMap (th z) := chartCompletionDerivation_cmp hk hH hcmpH th
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp
    (logDerivation_prod_pow_mem_span th (fun j => Q.sliceChart.monomialParam j) (fun j => hth (.inl j)) Q.scaleExponent)
  set cP : PowerSeries (ChartCompletion Q.sliceChart) := -(PowerSeries.X * PowerSeries.C (Q.sliceCompletionMap q))
  set T := optionVarDerivation Th' cP
  refine ⟨(Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer T, ⟨1, one_ne_zero, T, fun x => by rw [map_one, _root_.one_mul]; rfl,
    fun N => ⟨N + 1, fun x hx => (isTwistedDerivation_of_derivation T).map_mem_pow _ N x hx⟩⟩, ?_, fun z => ?_⟩
  · show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (T (Q.βb Q.completedSliceElement)) = 0
    have hm : Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) = e.symm (PowerSeries.C (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))) := incl_eq_optionEquivLeft_symm_C Q hincl _
    have hXn : e.symm PowerSeries.X = X none := by rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_none]
    have hTX : T (X none) = -(X none * e.symm (PowerSeries.C (Q.sliceCompletionMap q))) := by
      rw [optionVarDerivation_apply, optionVarDerivationFun_X_none, map_neg, map_mul, hXn]
    have hTm : T (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))) =
        e.symm (PowerSeries.C (Q.sliceCompletionMap q)) * Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) := by
      have hq' : th (sliceScaleMonomial Q.sliceChart Q.scaleExponent) = q * sliceScaleMonomial Q.sliceChart Q.scaleExponent := hq.symm
      rw [hm, optionVarDerivation_apply, optionVarDerivationFun_C, hTh', hq', map_mul, map_mul, map_mul]
    rw [hβu, Derivation.leibniz, hTX, hTm, smul_eq_mul, smul_eq_mul]
    rw [← map_zero (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)]
    congr 1
    ring
  · show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (T (Q.completionInclusion (Q.sliceCompletionMap z))) = _
    rw [incl_eq_optionEquivLeft_symm_C Q hincl, optionVarDerivation_apply, optionVarDerivationFun_C, hTh', ← incl_eq_optionEquivLeft_symm_C Q hincl]

end Thu

end Foliation.AllRanks.Local.Slicing

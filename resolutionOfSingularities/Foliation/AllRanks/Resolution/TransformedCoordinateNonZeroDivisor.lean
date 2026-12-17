import Foliation.AllRanks.Resolution.BlowupChartRingMap

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

section M
variable {M : Type u} [CommRing M] (Δ : DerivationDatum M)

lemma datum_act_natCast_eq_zero (η : Fin Δ.rank → M) (k : ℕ) : Δ.action η (k : M) = 0 := by
  simp [DerivationDatum.action]

lemma datum_act_iterate_zero (η : Fin Δ.rank → M) (k : ℕ) : (Δ.action η)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, act_zero_right]

lemma datum_act_iterate_mul_of_act_eq_one (Y : Fin Δ.rank → M) (x : M) (hY : Δ.action Y x = 1) (g : M) :
    ∀ k : ℕ, (Δ.action Y)^[k + 1] (x * g) = ((k + 1 : ℕ) : M) * (Δ.action Y)^[k] g + x * (Δ.action Y)^[k + 1] g := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, Nat.cast_one, one_mul]
    rw [act_mul_right, hY]; ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, act_add_right, act_mul_right, act_mul_right,
      datum_act_natCast_eq_zero Δ, hY, ← Function.iterate_succ_apply' (Δ.action Y) k g,
      ← Function.iterate_succ_apply' (Δ.action Y) (k + 1) g]
    push_cast
    ring

lemma datum_mul_eq_zero_of_act_eq_one (hD : Δ.IsLieDatum) (Y : Fin Δ.rank → M) (x : M) (hY : Δ.action Y x = 1) (f : M)
    (hf : x * f = 0) : f = 0 := by
  have := hD.1
  have hC : ∀ n : ℕ, ∀ j : ℕ, (Δ.action Y)^[j] f ∈ Ideal.span {x} ^ n := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      have e := datum_act_iterate_mul_of_act_eq_one Δ Y x hY f j
      rw [hf, datum_act_iterate_zero] at e
      obtain ⟨u, hu⟩ := hD.2.1 (j + 1) (by omega)
      have e2 : (Δ.action Y)^[j] f = x * (-(((u⁻¹ : Mˣ) : M)) * (Δ.action Y)^[j + 1] f) := by
        have h1 : ((u⁻¹ : Mˣ) : M) * ((j + 1 : ℕ) : M) = 1 := by rw [← hu]; exact u.inv_mul
        linear_combination (-((u⁻¹ : Mˣ) : M)) * e - (Δ.action Y)^[j] f * h1
      rw [e2, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) (Ideal.mul_mem_left _ _ (ih (j + 1)))
  have hmem : f ∈ (⨅ i : ℕ, (Ideal.span {x}) ^ i • ⊤ : Submodule M M) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact hC i 0
  obtain ⟨⟨r, hr⟩, hrf⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (Ideal.span {x}) f).mp hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  simp only [smul_eq_mul] at hrf
  rw [← hrf, mul_assoc, hf, mul_zero]

end M

section L
variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma blowupChartData_poly_monic (hwN : ci.denominator * ci.exponent ≠ 0) : ci.radicalPolynomial.Monic := by
  unfold BlowupChartData.radicalPolynomial
  exact Polynomial.monic_X_pow_sub_C _ hwN

lemma kummerAlgebra_of_mul_eq_zero_of_nonZeroDivisor (hwN : ci.denominator * ci.exponent ≠ 0) (x : M) (hx : ∀ f : M, x * f = 0 → f = 0) (b : ci.AdjoinRadical)
    (hb : AdjoinRoot.of ci.radicalPolynomial x * b = 0) : b = 0 := by
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    have hm := blowupChartData_poly_monic ci hwN
    rcases subsingleton_or_nontrivial M with hM | hM
    · have : p = 0 := Subsingleton.elim _ _
      rw [this, _root_.map_zero]
    rw [← AdjoinRoot.mk_C, ← _root_.map_mul, AdjoinRoot.mk_eq_zero] at hb
    rw [AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd hm]
    have hdiv : ci.radicalPolynomial ∣ C x * (p %ₘ ci.radicalPolynomial) := by
      have e := Polynomial.modByMonic_add_div p ci.radicalPolynomial
      have e' : p %ₘ ci.radicalPolynomial = p - ci.radicalPolynomial * (p /ₘ ci.radicalPolynomial) := eq_sub_of_add_eq e
      have : C x * (p %ₘ ci.radicalPolynomial) = C x * p - ci.radicalPolynomial * (C x * (p /ₘ ci.radicalPolynomial)) := by
        rw [e']; ring
      rw [this]
      exact dvd_sub hb (dvd_mul_right _ _)
    have hdeg : (C x * (p %ₘ ci.radicalPolynomial)).degree < ci.radicalPolynomial.degree :=
      lt_of_le_of_lt (by rw [← Polynomial.smul_eq_C_mul]; exact Polynomial.degree_smul_le x _)
        (Polynomial.degree_modByMonic_lt _ hm)
    have h0 : C x * (p %ₘ ci.radicalPolynomial) = 0 := by
      rw [← (Polynomial.modByMonic_eq_self_iff hm).mpr hdeg,
        (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdiv]
    ext n
    have := congrArg (fun q => q.coeff n) h0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
    rw [Polynomial.coeff_zero]
    exact hx _ this

lemma laurentChart_ι_mul_eq_zero_of_nonZeroDivisor (hwN : ci.denominator * ci.exponent ≠ 0) (x : M) (hx : ∀ f : M, x * f = 0 → f = 0) (z : ci.AdjoinRadicalAway)
    (hz : ci.toAdjoinRadicalAway x * z = 0) : z = 0 := by
  obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) z
  simp only at hat
  have h1 : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.of ci.radicalPolynomial x * a) = 0 := by
    rw [_root_.map_mul, ← hat, ← BlowupChartRing.ι_apply, ← mul_assoc, hz, zero_mul]
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) ci.AdjoinRadicalAway _).mp h1
  simp only at hj
  have h2 : AdjoinRoot.root ci.radicalPolynomial ^ j * a = 0 :=
    kummerAlgebra_of_mul_eq_zero_of_nonZeroDivisor ci hwN x hx _ (by rw [mul_left_comm]; exact hj)
  have h3 : z * algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (t : ci.AdjoinRadical) * ci.radical ^ j = 0 := by
    rw [hat, BlowupChartData.radical, ← _root_.map_pow, ← _root_.map_mul, mul_comm, h2, _root_.map_zero]
  obtain ⟨k, hk⟩ := t.2
  rw [← hk, _root_.map_pow, ← BlowupChartData.radical, mul_assoc, ← pow_add] at h3
  exact (((BlowupChartRing.isUnit_radical ci).pow _).mul_right_cancel (h3.trans (zero_mul _).symm))

end L

end

theorem x'_zero_mul_eq_zero_chartRing {M : Type u} [CommRing M] (Δ : DerivationDatum M) (ci : BlowupChartData M Δ.rank) (v : List ℚ)
    (hH : ci.ChartHypotheses Δ rfl v) (h0 : 0 < ci.numContacts) (m : ci.chartRing) (hm : ci.chartContact ⟨0, h0⟩ * (m : ci.AdjoinRadicalAway) = 0) :
    m = 0 := by
  have hY : Δ.action (ci.transversalField ⟨0, h0⟩) (ci.contact ⟨0, h0⟩) = 1 := by rw [hyp_act_Y_x_eq_ite hH, if_pos rfl]
  have hx : ∀ f : M, ci.contact ⟨0, h0⟩ * f = 0 → f = 0 := datum_mul_eq_zero_of_act_eq_one Δ hH.1 _ _ hY
  have hwN : ci.denominator * ci.exponent ≠ 0 := weight_mul_degree_ne_zero ci (hyp_one_le_weight hH) (hyp_one_le_order hH)
  apply Subtype.ext
  rw [BlowupChartData.chartContact, mul_assoc] at hm
  have h1 := laurentChart_ι_mul_eq_zero_of_nonZeroDivisor ci hwN _ hx _ hm
  have h2 := congrArg (fun z => ci.radicalZpow (ci.scaledWeight ⟨0, h0⟩ : ℤ) * z) h1
  simp only [mul_zero] at h2
  rw [← mul_assoc, BlowupChartRing.radicalZpow_mul_radicalZpow_neg, one_mul] at h2
  exact h2

end Foliation.AllRanks.Resolution

end

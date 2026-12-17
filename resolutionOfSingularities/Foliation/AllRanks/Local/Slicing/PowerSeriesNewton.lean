import Foliation.AllRanks.Local.Slicing.HomogenizedIndependence
import Foliation.CodimOne.Local.NewtonLemmaMvPowerSeries
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.Slicing

section

open Polynomial

section Cong

variable {R : Type*} [CommRing R]

theorem eval_sub_eval_mem_of_coeff_sub_mem {J : Ideal R} (f f0 : R[X]) (hc : ∀ i, f.coeff i - f0.coeff i ∈ J) (t : R) :
    f.eval t - f0.eval t ∈ J := by
  rw [← eval_sub, eval_eq_sum_range]
  exact J.sum_mem fun i _ => J.mul_mem_right _ (by rw [coeff_sub]; exact hc i)

theorem derivative_eval_sub_eval_mem_of_coeff_sub_mem {J : Ideal R} (f f0 : R[X]) (hc : ∀ i, f.coeff i - f0.coeff i ∈ J) (t : R) :
    f.derivative.eval t - f0.derivative.eval t ∈ J := by
  apply eval_sub_eval_mem_of_coeff_sub_mem
  intro i
  rw [coeff_derivative, coeff_derivative, ← sub_mul]
  exact J.mul_mem_right _ (hc (i + 1))

theorem aeval_sub_aeval_mem_of_sub_mem {k : Type*} [CommRing k] [Algebra k R] {ι : Type*} (J : Ideal R) (u v : ι → R)
    (huv : ∀ i, u i - v i ∈ J) (q : MvPolynomial ι k) : MvPolynomial.aeval u q - MvPolynomial.aeval v q ∈ J := by
  rw [← Ideal.Quotient.eq]
  have e : ∀ w : ι → R, Ideal.Quotient.mk J (MvPolynomial.aeval w q) =
      MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ k J (w i)) q :=
    fun w => MvPolynomial.comp_aeval_apply w (Ideal.Quotient.mkₐ k J) q
  rw [e, e, show (fun i => Ideal.Quotient.mkₐ k J (u i)) = (fun i => Ideal.Quotient.mkₐ k J (v i)) from
    _root_.funext fun i => Ideal.Quotient.eq.mpr (huv i)]

end Cong

section Laurent

variable {R : Type*} [CommRing R] [IsDomain R] {r : ℕ} (x : Fin r → R)

theorem exists_mem_pow_sub_mul_laurentMonomial (hx : ∀ j, x j ≠ 0) {M c : ℕ} (hcM : c ≤ M) (γ : Fin r → ℤ) (hγ : ∀ j, γ j ≤ c)
    {ρ : R} (hρ : ρ ∈ Ideal.span {∏ j, x j} ^ M) :
    ∃ ρ' ∈ Ideal.span {∏ j, x j} ^ (M - c),
      algebraMap R (FractionRing R) ρ * ∏ j, algebraMap R (FractionRing R) (x j) ^ (-γ j) =
        algebraMap R (FractionRing R) ρ' := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hρ
  obtain ⟨t, rfl⟩ := hρ
  refine ⟨t * (∏ j, x j) ^ (M - c) * ∏ j, x j ^ (c - γ j).toNat, ?_, ?_⟩
  · rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · have hx' : ∀ j, algebraMap R (FractionRing R) (x j) ≠ 0 := fun j =>
      (_root_.map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (hx j)
    simp only [_root_.map_mul, _root_.map_pow, _root_.map_prod]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : ((c - γ j).toNat : ℤ) = c - γ j := Int.toNat_of_nonneg (by linarith [hγ j])
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx' j), ← zpow_add₀ (hx' j), h1]
    congr 1
    push_cast [Nat.cast_sub hcM]
    ring

theorem unit_mul_laurentMonomial_dvd_mem_pow (hx : ∀ j, x j ≠ 0) (h w : R) (hw : IsUnit w) (γ : Fin r → ℤ) {c : ℕ} (hγ : ∀ j, γ j ≤ c)
    (hh : algebraMap R (FractionRing R) h =
      algebraMap R (FractionRing R) w * ∏ j, algebraMap R (FractionRing R) (x j) ^ γ j)
    (m : ℕ) (hm : c ≤ m) (ρ : R) (hρ : ρ ∈ Ideal.span {∏ j, x j} ^ m) :
    ∃ ρ' ∈ Ideal.span {∏ j, x j} ^ (m - c), ρ = h * ρ' := by
  obtain ⟨ρ1, hρ1, he⟩ := exists_mem_pow_sub_mul_laurentMonomial x hx hm γ hγ hρ
  obtain ⟨u, rfl⟩ := hw
  refine ⟨(↑u⁻¹ : R) * ρ1, Ideal.mul_mem_left _ _ hρ1, ?_⟩
  apply IsFractionRing.injective R (FractionRing R)
  have hx' : ∀ j, algebraMap R (FractionRing R) (x j) ≠ 0 := fun j =>
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (hx j)
  rw [_root_.map_mul, _root_.map_mul, ← he, hh]
  have hu : algebraMap R (FractionRing R) (↑u⁻¹ : R) * algebraMap R (FractionRing R) (u : R) = 1 := by
    rw [← _root_.map_mul, Units.inv_mul, _root_.map_one]
  have hp : (∏ j, algebraMap R (FractionRing R) (x j) ^ γ j) * ∏ j, algebraMap R (FractionRing R) (x j) ^ (-γ j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by rw [← zpow_add₀ (hx' j), add_neg_cancel, zpow_zero]
  calc algebraMap R (FractionRing R) ρ
      = algebraMap R (FractionRing R) ρ * ((algebraMap R (FractionRing R) (↑u⁻¹ : R) * algebraMap R (FractionRing R) (u : R)) *
          ((∏ j, algebraMap R (FractionRing R) (x j) ^ γ j) * ∏ j, algebraMap R (FractionRing R) (x j) ^ (-γ j))) := by
        rw [hu, hp, one_mul, mul_one]
    _ = _ := by ring

end Laurent

section Newton

open MvPowerSeries IsLocalRing

variable {σ : Type*} [Fintype σ] {κ : Type*} [Field κ] {r : ℕ} (xv : Fin r → σ)

theorem prod_X_pow_eq_monomial (K : ℕ) (s : Finset (Fin r)) :
    ∏ j ∈ s, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ^ K = MvPowerSeries.monomial (∑ j ∈ s, Finsupp.single (xv j) K) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, MvPowerSeries.monomial_mul_monomial, _root_.mul_one]

theorem span_prod_X_pow_eq_span_monomial (K : ℕ) :
    Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ K =
      Ideal.span {MvPowerSeries.monomial (∑ j, Finsupp.single (xv j) K) (1 : κ)} := by
  rw [Ideal.span_singleton_pow, ← Finset.prod_pow, prod_X_pow_eq_monomial]

theorem X_mem_maximalIdeal (s : σ) : (MvPowerSeries.X s : MvPowerSeries σ κ) ∈ maximalIdeal (MvPowerSeries σ κ) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

theorem span_prod_X_pow_le_maximalIdeal (hr : 0 < r) {K : ℕ} (hK : 1 ≤ K) :
    Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ K ≤ maximalIdeal (MvPowerSeries σ κ) := by
  refine (Ideal.pow_le_pow_right hK).trans ?_
  rw [pow_one, Ideal.span_le, Set.singleton_subset_iff]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
  exact Ideal.mul_mem_left _ _ (X_mem_maximalIdeal _)

theorem prod_X_ne_zero : (∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ h => by
    classical
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (xv j) 1)) h
    simp [MvPowerSeries.coeff_X] at this

theorem exists_unique_root_of_coeff_close_newton (hr : 0 < r) (f f0 : (MvPowerSeries σ κ)[X]) (b h : MvPowerSeries σ κ) (c M : ℕ)
    (hf0 : f0.eval b = 0) (hh : f0.derivative.eval b = h)
    (hdiv : ∀ m, c ≤ m → ∀ ρ ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ m,
      ∃ ρ' ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (m - c), ρ = h * ρ')
    (hM : 2 * c + 1 ≤ M)
    (hcoef : ∀ i, f.coeff i - f0.coeff i ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ M) :
    ∃ z ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (M - 2 * c), f.eval (b + h * z) = 0 ∧
      ∀ t ∈ maximalIdeal (MvPowerSeries σ κ), f.eval (b + h * t) = 0 → t = z := by
  letI : HenselianLocalRing (MvPowerSeries σ κ) := Curves.Local.Derivations.mvPowerSeries_henselian σ κ
  set PP := ∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)
  have hh0 : h ≠ 0 := by
    intro h0
    obtain ⟨ρ', _, hρ'⟩ := hdiv c le_rfl (PP ^ c) (by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    rw [h0, MulZeroClass.zero_mul] at hρ'
    exact pow_ne_zero c (prod_X_ne_zero xv) hρ'

  have hfb : f.eval b ∈ Ideal.span {PP} ^ M := by
    have := eval_sub_eval_mem_of_coeff_sub_mem f f0 hcoef b
    rwa [hf0, sub_zero] at this
  obtain ⟨ρ1, hρ1, e1⟩ := hdiv M (by omega) _ hfb
  obtain ⟨δ, hδ, e2⟩ := hdiv (M - c) (by omega) _ hρ1
  have hδ' : δ ∈ Ideal.span {PP} ^ (M - 2 * c) := by
    have : M - c - c = M - 2 * c := by omega
    rwa [this] at hδ
  have hδm : δ ∈ maximalIdeal (MvPowerSeries σ κ) := span_prod_X_pow_le_maximalIdeal xv hr (by omega) hδ'

  have hf'b : f.derivative.eval b - h ∈ Ideal.span {PP} ^ M := by
    have := derivative_eval_sub_eval_mem_of_coeff_sub_mem f f0 hcoef b
    rwa [hh] at this
  obtain ⟨ε, hε, e3⟩ := hdiv M (by omega) _ hf'b
  have hεm : ε ∈ maximalIdeal (MvPowerSeries σ κ) := span_prod_X_pow_le_maximalIdeal xv hr (by omega) hε
  have hw : IsUnit (1 + ε) := by
    by_contra hn
    have h1 : 1 + ε ∈ maximalIdeal (MvPowerSeries σ κ) := hn
    have : (1 : MvPowerSeries σ κ) ∈ maximalIdeal (MvPowerSeries σ κ) := by
      have := Ideal.sub_mem _ h1 hεm
      rwa [add_sub_cancel_right] at this
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hfe : f.eval b = h ^ 2 * δ := by rw [e1, e2]; ring
  have hf'e : f.derivative.eval b = (1 + ε) * h := by
    have : f.derivative.eval b = h + h * ε := by rw [← e3]; ring
    rw [this]; ring
  obtain ⟨z, hzm, hz, _, hzmon, huniq⟩ := CodimOne.Local.newtonLemma_mvPowerSeries f b h (1 + ε) δ hh0 hw hδm hfe hf'e
  refine ⟨z, ?_, hz, huniq⟩
  rw [span_prod_X_pow_eq_span_monomial] at hδ' ⊢
  exact hzmon _ hδ'

theorem exists_unique_root_fraction_near_root (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) (hr : 0 < r)
    (f f0 : (MvPowerSeries σ κ)[X]) (b W : MvPowerSeries σ κ) (hW : IsUnit W) (γ : Fin r → ℤ) (c s N D0 : ℕ)
    (hγ : ∀ j, γ j ≤ c) (hf0 : f0.eval b = 0)
    (hh : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (f0.derivative.eval b) =
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) W * ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ γ j)
    (hcoef : ∀ i, f.coeff i - f0.coeff i ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (N + 1))
    (PtF : (FractionRing (MvPowerSeries σ κ))[X]) (G : FractionRing (MvPowerSeries σ κ)) (hG : G ≠ 0) (Dg : ℕ)
    (hrel : ∀ (t : MvPowerSeries σ κ) (at' : FractionRing (MvPowerSeries σ κ)),
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) t = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ((∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) ^ s) * at' →
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (f.eval t) = G * algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ((∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) ^ s) ^ Dg * PtF.eval at')
    (aF : FractionRing (MvPowerSeries σ κ))
    (hb : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) b = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ((∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) ^ s) * aF)
    (hD0 : 2 * c + s ≤ D0) (hN : 2 * D0 ≤ N) :
    ∃ at0 : FractionRing (MvPowerSeries σ κ), PtF.IsRoot at0 ∧
      (∃ t : MvPowerSeries σ κ, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) t = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ((∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) ^ s) * at0) ∧
      (∃ ε ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (N + 1 - (2 * c + s)), at0 - aF = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ε) ∧
      ∀ at' : FractionRing (MvPowerSeries σ κ), PtF.IsRoot at' →
        (∃ ε ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (N + 1 - D0), at' - aF = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ε) →
        at' = at0 := by
  set PP := ∏ j, (MvPowerSeries.X (xv j) : (MvPowerSeries σ κ))
  have hinj := IsFractionRing.injective (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ))
  have hPP0 : PP ≠ 0 := prod_X_ne_zero xv
  have hπ0 : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) ≠ 0 := (_root_.map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ hPP0)
  have hdiv := unit_mul_laurentMonomial_dvd_mem_pow (fun j => MvPowerSeries.X (xv j)) hxv _ W hW γ hγ hh
  obtain ⟨z, hz, hfz, huniq⟩ := exists_unique_root_of_coeff_close_newton xv hr f f0 b (f0.derivative.eval b) c (N + 1) hf0 rfl hdiv
    (by omega) hcoef
  set h := f0.derivative.eval b
  set at0 := algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (b + h * z) / algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s)
  have hat0 : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (b + h * z) = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) * at0 := by
    rw [mul_div_cancel₀ _ hπ0]
  refine ⟨at0, ?_, ⟨_, hat0⟩, ?_, ?_⟩
  · have h1 := hrel _ _ hat0
    rw [hfz, _root_.map_zero] at h1
    have h2 : G * algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) ^ Dg ≠ 0 := mul_ne_zero hG (pow_ne_zero _ hπ0)
    exact (mul_eq_zero.mp h1.symm).resolve_left h2
  ·
    have hhz : h * z ∈ Ideal.span {PP} ^ (N + 1 - 2 * c) := Ideal.mul_mem_left _ _ hz
    obtain ⟨ρ, hρ, hρe⟩ := exists_mem_pow_sub_mul_laurentMonomial (fun j => (MvPowerSeries.X (xv j) : (MvPowerSeries σ κ))) hxv (c := s) (M := N + 1 - 2 * c) (by omega)
      (fun _ => (s : ℤ)) (fun _ => le_rfl) hhz
    refine ⟨ρ, by rwa [show N + 1 - (2 * c + s) = N + 1 - 2 * c - s by omega], ?_⟩
    rw [← hρe]
    have e1 : at0 - aF = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (h * z) / algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) := by
      rw [eq_div_iff hπ0, sub_mul, mul_comm at0, ← hat0, mul_comm aF, ← hb, _root_.map_add, add_sub_cancel_left]
    rw [e1, div_eq_mul_inv]
    congr 1
    rw [_root_.map_pow, _root_.map_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast]
  · rintro at' hroot ⟨ε, hε, he⟩
    have hε' : PP ^ s * ε ∈ Ideal.span {PP} ^ (N + 1 - D0 + s) := by
      rw [pow_add, mul_comm (Ideal.span {PP} ^ _), Ideal.span_singleton_pow]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hε
    obtain ⟨τ, hτ, hτe⟩ := hdiv (N + 1 - D0 + s) (by omega) _ hε'
    have hτm : τ ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ κ) := span_prod_X_pow_le_maximalIdeal xv hr (by omega) hτ
    have ht : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (b + h * τ) = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) * at' := by
      rw [← hτe, _root_.map_add, hb, _root_.map_mul, ← he]; ring
    have h1 := hrel _ _ ht
    rw [hroot.eq_zero, MulZeroClass.mul_zero] at h1
    have h2 : f.eval (b + h * τ) = 0 := hinj (h1.trans (_root_.map_zero _).symm)
    have h3 := huniq τ hτm h2
    have h4 : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) * at' = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (PP ^ s) * at0 := by
      rw [← ht, ← hat0, h3]
    exact mul_left_cancel₀ hπ0 h4

end Newton

end

end Foliation.AllRanks.Local.Slicing

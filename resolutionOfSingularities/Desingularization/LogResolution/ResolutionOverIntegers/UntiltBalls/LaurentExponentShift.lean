import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.Algebra.MvPolynomial.Funext
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def valLtOneIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (V.v.map_add x y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one c)) hx

theorem mem_valLtOneIdeal_iff (V : PerfectCompleteValuation p O) (x : O) : x ∈ valLtOneIdeal V ↔ V.v x < 1 := Iff.rfl

theorem isUnit_of_v_eq_one (V : PerfectCompleteValuation p O) {x : O} (hx : V.v x = 1) : IsUnit x :=
  isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [hx, map_one]))

theorem v_eq_one_of_not_mem_valLtOneIdeal (V : PerfectCompleteValuation p O) {x : O} (hx : x ∉ valLtOneIdeal V) : V.v x = 1 :=
  le_antisymm (V.le_one x) (not_lt.mp hx)

theorem v_units_eq_one (V : PerfectCompleteValuation p O) (u : Oˣ) : V.v (u : O) = 1 := by
  refine le_antisymm (V.le_one _) ?_
  have h : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : ℝ≥0) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := h.symm
    _ ≤ V.v (u : O) * 1 := mul_le_mul_of_nonneg_left (V.le_one _) (by positivity)
    _ = V.v (u : O) := mul_one _

theorem valLtOneIdeal_isMaximal (V : PerfectCompleteValuation p O) : (valLtOneIdeal V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_valLtOneIdeal_iff], fun J x hle hx hxJ => ?_⟩
  obtain ⟨u, rfl⟩ := isUnit_of_v_eq_one V (v_eq_one_of_not_mem_valLtOneIdeal V hx)
  have : ((u⁻¹ : Oˣ) : O) * u ∈ J := J.mul_mem_left _ hxJ
  simpa using this

theorem infinite_quotient_valLtOneIdeal (V : PerfectCompleteValuation p O) : Infinite (O ⧸ valLtOneIdeal V) := by
  classical
  refine ⟨fun hfin => ?_⟩
  have := Fintype.ofFinite (O ⧸ valLtOneIdeal V)
  let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := valLtOneIdeal V))
  obtain ⟨w, hw⟩ := V.res_infinite (Finset.univ.image lift)
  have h1 := hw (lift (Ideal.Quotient.mk (valLtOneIdeal V) w)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h2 : Ideal.Quotient.mk (valLtOneIdeal V) (lift (Ideal.Quotient.mk (valLtOneIdeal V) w)) =
      Ideal.Quotient.mk (valLtOneIdeal V) w := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq] at h2
  have h3 : w - lift (Ideal.Quotient.mk (valLtOneIdeal V) w) ∈ valLtOneIdeal V := by
    have := (valLtOneIdeal V).neg_mem h2
    rwa [neg_sub] at this
  rw [mem_valLtOneIdeal_iff, h1] at h3
  exact lt_irrefl _ h3

def exponentShift {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (i : Fin l) : ℕ := S.sup fun J => (-(J i)).toNat

theorem add_exponentShift_nonneg {l : ℕ} (S : Finset (Fin l →₀ ℤ)) {J : Fin l →₀ ℤ} (hJ : J ∈ S) (i : Fin l) :
    0 ≤ J i + (exponentShift S i : ℤ) := by
  have h : (-(J i)).toNat ≤ exponentShift S i := Finset.le_sup (f := fun J : Fin l →₀ ℤ => (-(J i)).toNat) hJ
  have h2 : -(J i) ≤ ((-(J i)).toNat : ℤ) := Int.self_le_toNat _
  omega

noncomputable def shiftedExponent {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (J : Fin l →₀ ℤ) : Fin l →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (J i + (exponentShift S i : ℤ)).toNat

theorem shiftedExponent_injOn {l : ℕ} (S : Finset (Fin l →₀ ℤ)) {J J' : Fin l →₀ ℤ} (hJ : J ∈ S) (hJ' : J' ∈ S)
    (h : shiftedExponent S J = shiftedExponent S J') : J = J' := by
  ext i
  have h1 := congrArg (fun e : Fin l →₀ ℕ => e i) h
  simp only [shiftedExponent, Finsupp.coe_equivFunOnFinite_symm] at h1
  have a := add_exponentShift_nonneg S hJ i
  have b := add_exponentShift_nonneg S hJ' i
  omega

theorem exists_v_sum_mul_prod_pow_eq_one (V : PerfectCompleteValuation p O) {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O)
    {J0 : Fin l →₀ ℤ} (hJ0 : J0 ∈ S) (ha : V.v (a J0) = 1) :
    ∃ γ : Fin l → Oˣ, V.v (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) = 1 := by
  classical
  have := valLtOneIdeal_isMaximal V
  let _ : Field (O ⧸ valLtOneIdeal V) := Ideal.Quotient.field (valLtOneIdeal V)
  have := infinite_quotient_valLtOneIdeal V
  let mk := Ideal.Quotient.mk (valLtOneIdeal V)
  let Q : MvPolynomial (Fin l) O := ∑ J ∈ S, MvPolynomial.monomial (shiftedExponent S J) (a J)
  let Qb := MvPolynomial.map mk Q
  have hcoeff : Qb.coeff (shiftedExponent S J0) = mk (a J0) := by
    simp only [Qb, MvPolynomial.coeff_map, Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single J0 (fun J hJ hne => if_neg (fun h => hne (shiftedExponent_injOn S hJ hJ0 h)))
      (fun h => absurd hJ0 h), if_pos rfl]
  have hQb : Qb ≠ 0 := fun h => by
    have h0 : mk (a J0) = 0 := by rw [← hcoeff, h, MvPolynomial.coeff_zero_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_valLtOneIdeal_iff, ha] at h0
    exact lt_irrefl _ h0
  have hR : Qb * ∏ i, MvPolynomial.X i ≠ 0 :=
    mul_ne_zero hQb (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
  obtain ⟨x, hx⟩ : ∃ x : Fin l → O ⧸ valLtOneIdeal V, MvPolynomial.eval x (Qb * ∏ i, MvPolynomial.X i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hR (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, map_prod] at hx
  simp only [MvPolynomial.eval_X] at hx
  have hxi : ∀ i, x i ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) i (Finset.mem_univ _)
  have hQx : MvPolynomial.eval x Qb ≠ 0 := left_ne_zero_of_mul hx
  let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := valLtOneIdeal V))
  have hlift : ∀ y, mk (lift y) = y := Function.surjInv_eq _
  have hv : ∀ i, V.v (lift (x i)) = 1 := fun i => v_eq_one_of_not_mem_valLtOneIdeal V (fun hm => hxi i (by
    rw [← hlift (x i)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  let γ : Fin l → Oˣ := fun i => (isUnit_of_v_eq_one V (hv i)).unit
  have hγ : ∀ i, (γ i : O) = lift (x i) := fun i => IsUnit.unit_spec _
  refine ⟨γ, ?_⟩
  have hevalQ : mk (MvPolynomial.eval (fun i => (γ i : O)) Q) = MvPolynomial.eval x Qb := by
    show mk (MvPolynomial.eval₂ (RingHom.id O) _ Q) = _
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map, RingHom.comp_id]
    congr 1
    funext i
    simp only [Function.comp_apply, hγ, hlift]
  have hv1 : V.v (MvPolynomial.eval (fun i => (γ i : O)) Q) = 1 := v_eq_one_of_not_mem_valLtOneIdeal V (fun hm =>
    hQx (by rw [← hevalQ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have hid : MvPolynomial.eval (fun i => (γ i : O)) Q =
      (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) * ((∏ i, γ i ^ (exponentShift S i : ℤ) : Oˣ) : O) := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show shiftedExponent S J i = (J i + (exponentShift S i : ℤ)).toNat by simp [shiftedExponent], ← zpow_add]
    conv_rhs => rw [← Int.toNat_of_nonneg (add_exponentShift_nonneg S hJ i)]
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hid, map_mul, v_units_eq_one, mul_one] at hv1
  exact hv1

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

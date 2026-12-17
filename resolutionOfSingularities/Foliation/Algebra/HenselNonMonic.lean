import Mathlib

open Polynomial IsLocalRing

namespace Foliation.Algebra

theorem exists_root_of_henselian_nonmonic {R : Type*} [CommRing R] [HenselianLocalRing R]
    (p : R[X]) (a₀ : R) (h0 : p.eval a₀ ∈ maximalIdeal R)
    (h1 : IsUnit (p.derivative.eval a₀)) :
    ∃ a : R, p.IsRoot a ∧ a - a₀ ∈ maximalIdeal R := by
  set q := taylor a₀ p with hq
  set c0 := p.eval a₀ with hc0
  set c1 := p.derivative.eval a₀ with hc1
  set N := q.natDegree with hN
  have hq0 : q.coeff 0 = c0 := taylor_coeff_zero _ _
  have hq1 : q.coeff 1 = c1 := taylor_coeff_one _ _
  have hN1 : 1 ≤ N := by
    apply le_natDegree_of_ne_zero
    rw [hq1]; exact h1.ne_zero
  set s : R[X] := 1 + X * (divX q).comp (C c0 * X) with hs
  have hs_eval : ∀ u, c0 * s.eval u = q.eval (c0 * u) := by
    intro u
    have := congrArg (eval (c0 * u)) (divX_mul_X_add q)
    simp only [eval_add, eval_mul, eval_X, eval_C] at this
    simp only [hs, eval_add, eval_one, eval_mul, eval_X, eval_comp, eval_C]
    rw [← this, hq0]; ring
  have hs_deg : s.natDegree ≤ N := by
    have h2 : ((divX q).comp (C c0 * X)).natDegree ≤ N - 1 := by
      refine (natDegree_comp_le).trans ?_
      rw [natDegree_divX_eq_natDegree_tsub_one]
      have : (C c0 * X : R[X]).natDegree ≤ 1 := (natDegree_C_mul_le c0 X).trans natDegree_X_le
      calc (q.natDegree - 1) * (C c0 * X : R[X]).natDegree ≤ (q.natDegree - 1) * 1 :=
            Nat.mul_le_mul_left _ this
        _ = N - 1 := by rw [mul_one]
    have h3 : (X * (divX q).comp (C c0 * X)).natDegree ≤ N := by
      refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := R)
      omega
    refine (natDegree_add_le _ _).trans ?_
    simp only [natDegree_one]
    omega
  have hs0 : s.coeff 0 = 1 := by simp [hs]
  set r := reflect N s with hr
  have hr_monic : r.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one N
    · exact natDegree_reflect_le.trans (max_le le_rfl hs_deg)
    · rw [hr, coeff_reflect, revAt_le le_rfl, Nat.sub_self, hs0]

  have hres0 : residue R c0 = 0 := (residue_eq_zero_iff c0).2 h0
  have hsbar : s.map (residue R) = 1 + X * C (residue R c1) := by
    simp only [hs, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_X,
      Polynomial.map_comp, map_C, hres0, _root_.map_zero, zero_mul, comp_zero]
    congr 2
    rw [eval_map, eval₂_at_zero, coeff_divX, zero_add, hq1]
  have hrbar : r.map (residue R) = X ^ (N - 1) * (X + C (residue R c1)) := by
    have e1 : r.map (residue R) = reflect N (s.map (residue R)) := by
      ext i; simp [hr, coeff_map, coeff_reflect]
    have hxc : (X * C (residue R c1) : (ResidueField R)[X]) = C (residue R c1) * X ^ 1 := by
      rw [pow_one, mul_comm]
    rw [e1, hsbar, reflect_add, reflect_one, hxc, reflect_C_mul_X_pow, revAt_le hN1]
    have : (X : (ResidueField R)[X]) ^ N = X ^ (N - 1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel hN1]
    rw [this]; ring
  have hc1bar : residue R c1 ≠ 0 := by
    rw [Ne, residue_eq_zero_iff]; exact fun h => (mem_maximalIdeal _).1 h h1
  have hred : ∀ x : R, residue R (r.eval x) = (r.map (residue R)).eval (residue R x) := by
    intro x; rw [eval_map, eval₂_at_apply]
  have hredd : ∀ x : R, residue R (r.derivative.eval x) =
      (r.map (residue R)).derivative.eval (residue R x) := by
    intro x; rw [derivative_map, eval_map, eval₂_at_apply]
  obtain ⟨y, hy, hyres⟩ := HenselianLocalRing.is_henselian r hr_monic (-c1)
    (by
      rw [← residue_eq_zero_iff, hred, hrbar, _root_.map_neg]; simp)
    (by
      rw [← residue_ne_zero_iff_isUnit, hredd, hrbar, derivative_mul, _root_.map_neg]
      simp only [derivative_add, derivative_X, derivative_C, add_zero, eval_add, eval_mul,
        eval_X, eval_C, neg_add_cancel, mul_zero, zero_add, mul_one, eval_pow]
      exact pow_ne_zero _ (neg_ne_zero.2 hc1bar))
  have hyu : IsUnit y := by
    rw [← residue_ne_zero_iff_isUnit]
    have : residue R (y - -c1) = 0 := (residue_eq_zero_iff _).2 hyres
    rw [_root_.map_sub, sub_eq_zero] at this
    rw [this, _root_.map_neg]; exact neg_ne_zero.2 hc1bar
  obtain ⟨Y, rfl⟩ := hyu
  let _ : Invertible ((Y⁻¹ : Rˣ) : R) := Units.invertible _
  have key := eval₂_reflect_mul_pow (RingHom.id R) ((Y⁻¹ : Rˣ) : R) N s hs_deg
  have hinv : ⅟((Y⁻¹ : Rˣ) : R) = (Y : R) := by
    simp
  rw [hinv, ← hr] at key
  simp only [eval₂_id] at key
  rw [hy.eq_zero, zero_mul] at key
  refine ⟨c0 * ((Y⁻¹ : Rˣ) : R) + a₀, ?_, ?_⟩
  · show p.eval _ = 0
    rw [← taylor_eval, ← hq, ← hs_eval, ← key, mul_zero]
  · rw [add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ h0

end Foliation.Algebra

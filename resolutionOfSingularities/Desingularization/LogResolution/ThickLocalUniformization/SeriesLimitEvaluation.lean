import Desingularization.LogResolution.ThickLocalUniformization.SeriesSolutionsOfEquations
open MvPowerSeries

namespace Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

variable {κ : Type*} [CommRing κ] {N : ℕ}

theorem exists_eq_C_add_sum_X_mul (φ : MvPowerSeries (Fin N) κ) :
    ∃ ψ : Fin N → MvPowerSeries (Fin N) κ, φ = C (φ 0) + ∑ i, X i * ψ i ∧ ∀ i, ψ i 0 = φ (Finsupp.single i 1) := by
  classical
  let ψ : Fin N → MvPowerSeries (Fin N) κ := fun i d => if ∀ j < i, d j = 0 then φ (d + Finsupp.single i 1) else 0
  refine ⟨ψ, ?_, fun i => by simp [ψ]⟩
  ext d
  have hc : ∀ i, coeff d (X i * ψ i) =
      if 1 ≤ d i ∧ ∀ j < i, d j = 0 then φ d else 0 := by
    intro i
    rw [X_def, coeff_monomial_mul]
    by_cases h1 : 1 ≤ d i
    · have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.2 h1
      rw [if_pos hle, one_mul]
      show ψ i (d - Finsupp.single i 1) = _
      have hiff : (∀ j < i, (d - Finsupp.single i 1 : Fin N →₀ ℕ) j = 0) ↔ ∀ j < i, d j = 0 := by
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj.ne, Nat.sub_zero]
      simp only [ψ, hiff, tsub_add_cancel_of_le hle, h1, true_and]
    · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.1 h)), if_neg (fun h => h1 h.1)]
  rw [map_add, map_sum]
  simp only [hc]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_C, if_pos rfl]
    simp [coeff_apply]
  · rw [coeff_C, if_neg hd, zero_add]
    have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hd
    let i₀ := d.support.min' hne
    have hi₀ : d i₀ ≠ 0 := Finsupp.mem_support_iff.1 (d.support.min'_mem hne)
    have hlt : ∀ j < i₀, d j = 0 := fun j hj => by
      by_contra h
      exact absurd (d.support.min'_le j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
    rw [Finset.sum_eq_single i₀, if_pos ⟨Nat.one_le_iff_ne_zero.2 hi₀, hlt⟩]
    · rfl
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · have := hlt j h; omega
      · exact hi₀ (h2 _ h)
    · simp

section
variable {B : Type*} [CommRing B] (K : Ideal B)

theorem map_sub_map_C_constantCoeff_mem (f : MvPowerSeries (Fin N) κ →+* B) (hX : ∀ i, f (X i) ∈ K) (φ : MvPowerSeries (Fin N) κ) :
    f φ - f (C (φ 0)) ∈ K := by
  obtain ⟨ψ, h, -⟩ := exists_eq_C_add_sum_X_mul φ
  have : f φ - f (C (φ 0)) = ∑ i, f (X i) * f (ψ i) := by
    conv_lhs => rw [h]
    simp only [map_add, map_sum, map_mul]
    rw [← h]; ring
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hX i)

theorem map_sub_linear_mem_sq (f : MvPowerSeries (Fin N) κ →+* B) (hX : ∀ i, f (X i) ∈ K) (φ : MvPowerSeries (Fin N) κ) :
    f φ - f (C (φ 0)) - ∑ i, f (C (φ (Finsupp.single i 1))) * f (X i) ∈ K ^ 2 := by
  obtain ⟨ψ, h, h0⟩ := exists_eq_C_add_sum_X_mul φ
  have e1 : f φ = f (C (φ 0)) + ∑ i, f (X i) * f (ψ i) := by
    conv_lhs => rw [h]
    simp only [map_add, map_sum, map_mul]
  have : f φ - f (C (φ 0)) - ∑ i, f (C (φ (Finsupp.single i 1))) * f (X i) =
      ∑ i, f (X i) * (f (ψ i) - f (C (ψ i 0))) := by
    rw [e1]
    simp only [h0, mul_sub, Finset.sum_sub_distrib, mul_comm]
    ring
  rw [this, pow_two]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hX i) (map_sub_map_C_constantCoeff_mem K f hX _)

theorem ringHom_ext_of_map_X_mem [IsHausdorff K B] (f f' : MvPowerSeries (Fin N) κ →+* B) (hX : ∀ i, f (X i) ∈ K)
    (hC : ∀ c, f (C c) = f' (C c)) (hx : ∀ i, f (X i) = f' (X i)) : f = f' := by
  have key : ∀ n : ℕ, ∀ φ, f φ - f' φ ∈ K ^ n := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      obtain ⟨ψ, h, -⟩ := exists_eq_C_add_sum_X_mul φ
      have e1 : f φ = f (C (φ 0)) + ∑ i, f (X i) * f (ψ i) := by
        conv_lhs => rw [h]
        simp only [map_add, map_sum, map_mul]
      have e2 : f' φ = f (C (φ 0)) + ∑ i, f (X i) * f' (ψ i) := by
        conv_lhs => rw [h]
        simp only [map_add, map_sum, map_mul, hC, hx]
      have : f φ - f' φ = ∑ i, f (X i) * (f (ψ i) - f' (ψ i)) := by
        rw [e1, e2]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [this, pow_succ']
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hX i) (ih _)
  exact RingHom.ext fun φ => eq_of_forall_sub_mem_pow K _ _ fun n => key n φ

theorem eval₂Hom_mem_pow_of_mem_idealOfVars_pow (g : κ →+* B) (x : Fin N → B) (hx : ∀ i, x i ∈ K) (n : ℕ) (p : MvPolynomial (Fin N) κ)
    (hp : p ∈ MvPolynomial.idealOfVars (Fin N) κ ^ n) : MvPolynomial.eval₂Hom g x p ∈ K ^ n := by
  have h1 : (MvPolynomial.idealOfVars (Fin N) κ).map (MvPolynomial.eval₂Hom g x) ≤ K := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa using hx i
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom g x) hp
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 n h2

theorem exists_evalHom_eq_seriesLimit [IsAdicComplete K B] (g : κ →+* B) (x : Fin N → B) (hx : ∀ i, x i ∈ K) :
    ∃ ev : MvPowerSeries (Fin N) κ →+* B, (∀ φ, ev φ = seriesLimit K (fun d => g (φ d)) x) ∧
      (∀ c, ev (C c) = g c) ∧ ∀ i, ev (X i) = x i := by
  classical
  let A := MvPolynomial.eval₂Hom g x
  have hT : ∀ (φ : MvPowerSeries (Fin N) κ) (n : ℕ), seriesLimit K (fun d => g (φ d)) x - A (truncTotal n φ) ∈ K ^ n := by
    intro φ n
    let p : MvPolynomial (Fin N) κ := ∑ d ∈ Finset.Iic (boxExponent n), MvPolynomial.monomial d (φ d)
    have hp : A p = truncatedSum (fun d => g (φ d)) x n := by
      simp only [p, A, truncatedSum, map_sum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, monomialValue]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp)]
    have hm : p - truncTotal n φ ∈ MvPolynomial.idealOfVars (Fin N) κ ^ n := by
      rw [MvPolynomial.mem_pow_idealOfVars_iff']
      intro d hd
      have hb : d ∈ Finset.Iic (boxExponent (k := N) n) := by
        rw [mem_Iic_boxExponent_iff]; intro i
        exact (Finsupp.le_degree i d).trans hd.le
      rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hd, sub_eq_zero]
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact (Finset.sum_eq_single d (fun b _ hbd => if_neg hbd) (fun h => absurd hb h)).trans (if_pos rfl)
    have h1 := eval₂Hom_mem_pow_of_mem_idealOfVars_pow K g x hx n _ hm
    have h2 := truncatedSum_sub_seriesLimit_mem_pow K (fun d => g (φ d)) x hx n
    have e : seriesLimit K (fun d => g (φ d)) x - A (truncTotal n φ) =
        A (p - truncTotal n φ) - (truncatedSum (fun d => g (φ d)) x n - seriesLimit K (fun d => g (φ d)) x) := by
      rw [map_sub, hp]; ring
    rw [e]; exact sub_mem h1 h2
  let S : MvPowerSeries (Fin N) κ → B := fun φ => seriesLimit K (fun d => g (φ d)) x
  have hpoly : ∀ p : MvPolynomial (Fin N) κ, S p = A p := fun p => eq_of_forall_sub_mem_pow K _ _ fun n => by
    have hm : truncTotal n (p : MvPowerSeries (Fin N) κ) - p ∈ MvPolynomial.idealOfVars (Fin N) κ ^ n :=
      (MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr fun d hd => by
        rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hd, MvPolynomial.coeff_coe, sub_self]
    have h1 := eval₂Hom_mem_pow_of_mem_idealOfVars_pow K g x hx n _ hm
    have e : S p - A p = (S p - A (truncTotal n (p : MvPowerSeries (Fin N) κ))) +
        A (truncTotal n (p : MvPowerSeries (Fin N) κ) - p) := by rw [map_sub]; ring
    rw [e]; exact add_mem (hT _ n) h1
  have hadd : ∀ φ ψ, S (φ + ψ) = S φ + S ψ := fun φ ψ => eq_of_forall_sub_mem_pow K _ _ fun n => by
    have e : S (φ + ψ) - (S φ + S ψ) = (S (φ + ψ) - A (truncTotal n (φ + ψ))) -
        (S φ - A (truncTotal n φ)) - (S ψ - A (truncTotal n ψ)) := by
      rw [map_add, map_add]; ring
    rw [e]; exact sub_mem (sub_mem (hT _ n) (hT _ n)) (hT _ n)
  have hmul : ∀ φ ψ, S (φ * ψ) = S φ * S ψ := fun φ ψ => eq_of_forall_sub_mem_pow K _ _ fun n => by
    have h1 := eval₂Hom_mem_pow_of_mem_idealOfVars_pow K g x hx n _ (truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars (n := n) φ ψ)
    have e : S (φ * ψ) - S φ * S ψ = (S (φ * ψ) - A (truncTotal n (φ * ψ))) +
        A (truncTotal n (φ * ψ) - truncTotal n φ * truncTotal n ψ) -
        (S φ - A (truncTotal n φ)) * S ψ - A (truncTotal n φ) * (S ψ - A (truncTotal n ψ)) := by
      rw [map_sub A, map_mul A]; ring
    rw [e]
    exact sub_mem (sub_mem (add_mem (hT _ n) h1) (Ideal.mul_mem_right _ _ (hT _ n))) (Ideal.mul_mem_left _ _ (hT _ n))
  refine ⟨⟨⟨⟨S, ?_⟩, hmul⟩, ?_, hadd⟩, fun φ => rfl, fun c => ?_, fun i => ?_⟩
  · have := hpoly 1; rwa [MvPolynomial.coe_one, map_one] at this
  · have := hpoly 0; rwa [MvPolynomial.coe_zero, map_zero] at this
  · have := hpoly (MvPolynomial.C c)
    rw [MvPolynomial.coe_C] at this
    exact this.trans (by simp [A])
  · have := hpoly (MvPolynomial.X i)
    rw [MvPolynomial.coe_X] at this
    exact this.trans (by simp [A])
end

end Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives

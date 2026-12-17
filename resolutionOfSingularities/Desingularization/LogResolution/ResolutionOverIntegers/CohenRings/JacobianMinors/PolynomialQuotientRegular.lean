import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence
open Polynomial

section
variable {D D' : Type*} [CommRing D] [CommRing D'] (ι : D →+* D') (x b : D) (y : D')

theorem dvd_of_dvd_pow_mul {c : D} (hb : ∀ c, x ∣ b * c → x ∣ c) (n : ℕ) (h : x ∣ b ^ n * c) : x ∣ c := by
  induction n generalizing c with
  | zero => simpa using h
  | succ n ih => exact hb c (ih (by rwa [pow_succ, mul_assoc] at h))

theorem map_sum_coeff_mul_pow_eq_pow_mul_eval₂ (hxy : ι x * y = ι b) (f : D[X]) {d : ℕ} (hd : f.natDegree ≤ d) :
    ι (∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ (d - i) * b ^ i) = ι x ^ d * f.eval₂ ι y := by
  rw [eval₂_eq_sum_range' ι (n := d + 1) (by omega), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, map_pow, ← hxy]
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  ring

theorem mem_span_of_eval₂_eq_zero (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c) :
    ∀ (d : ℕ) (f : D[X]), f.natDegree ≤ d → f.eval₂ ι y = 0 → f ∈ Ideal.span {C x * X - C b} := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro f hd hf
  have hs := map_sum_coeff_mul_pow_eq_pow_mul_eval₂ ι x b y hxy f hd
  rw [hf, mul_zero, ← map_zero ι] at hs
  have hs0 := hι hs
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hs0
  have hdv : x ∣ b ^ d * f.coeff d := by
    have h1 : x ∣ ∑ i ∈ Finset.range d, f.coeff i * x ^ (d - i) * b ^ i := by
      refine Finset.dvd_sum fun i hi => ?_
      have : d - i = (d - i - 1) + 1 := by have := Finset.mem_range.mp hi; omega
      rw [this, pow_succ]
      exact ⟨f.coeff i * x ^ (d - i - 1) * b ^ i, by ring⟩
    have h2 : b ^ d * f.coeff d = -(∑ i ∈ Finset.range d, f.coeff i * x ^ (d - i) * b ^ i) := by
      linear_combination hs0
    rw [h2]; exact (dvd_neg).2 h1
  obtain ⟨c', hc'⟩ := dvd_of_dvd_pow_mul x b hb d hdv
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hd
    rw [hf0, eval₂_C] at hf
    have : f.coeff 0 = 0 := hι (by rw [hf, map_zero])
    rw [hf0, this, map_zero]; exact zero_mem _
  · have hXd : (X : D[X]) ^ d = X ^ (d - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hg : C c' * X ^ (d - 1) * (C x * X - C b) = C (x * c') * X ^ d - C (c' * b) * X ^ (d - 1) := by
      rw [hXd, C_mul, C_mul]; ring
    set f' := f - C c' * X ^ (d - 1) * (C x * X - C b) with hf'
    have hf'd : f'.natDegree ≤ d - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hf', hg, coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      rcases Nat.lt_or_ge d N with hN' | hN'
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hN'), if_neg (by omega), if_neg (by omega)]; ring
      · have : N = d := by omega
        subst this
        rw [if_pos rfl, if_neg (by omega), ← hc']; ring
    have hf'e : f'.eval₂ ι y = 0 := by
      simp only [hf', eval₂_sub, hf, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow, hxy]
      ring
    have hmem := ih (d - 1) (by omega) f' hf'd hf'e
    have : f = f' + C c' * X ^ (d - 1) * (C x * X - C b) := by rw [hf']; ring
    rw [this]; exact add_mem hmem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

theorem ker_eval₂RingHom_eq_span (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c) :
    RingHom.ker (eval₂RingHom ι y) = Ideal.span {C x * X - C b} := by
  apply le_antisymm
  · intro f hf
    exact mem_span_of_eval₂_eq_zero ι x b y hι hxy hb _ f le_rfl (by simpa using hf)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [hxy]
end

section
variable {D D' : Type*} [CommRing D] [CommRing D'] (ι : D →+* D') (x b : D) (y : D')

theorem ker_quotient_comp_eval₂RingHom_eq_map_C (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c)
    (hsurj : Function.Surjective (eval₂RingHom ι y)) (J : Ideal D) (hxJ : x ∈ J) (hbJ : b ∈ J) :
    RingHom.ker ((Ideal.Quotient.mk (J.map ι)).comp (eval₂RingHom ι y)) = J.map C := by
  have hc : (eval₂RingHom ι y).comp C = ι := by ext; simp
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hf
    have he : J.map ι = (J.map C).map (eval₂RingHom ι y) := by rw [Ideal.map_map, hc]
    rw [he, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
      ker_eval₂RingHom_eq_span ι x b y hι hxy hb] at hf
    have hle : J.map C ⊔ Ideal.span {C x * X - C b} ≤ J.map C := by
      refine sup_le le_rfl ?_
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hxJ)) (Ideal.mem_map_of_mem _ hbJ)
    exact hle hf
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    simpa using Ideal.mem_map_of_mem ι hj

theorem exists_ringEquiv_polynomial_quotient (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c)
    (hsurj : Function.Surjective (eval₂RingHom ι y)) (J : Ideal D) (hxJ : x ∈ J) (hbJ : b ∈ J) :
    ∃ e : (D ⧸ J)[X] ≃+* D' ⧸ J.map ι, ∀ d : D, e (C (Ideal.Quotient.mk J d)) = Ideal.Quotient.mk _ (ι d) := by
  have hs2 : Function.Surjective ((Ideal.Quotient.mk (J.map ι)).comp (eval₂RingHom ι y)) :=
    Ideal.Quotient.mk_surjective.comp hsurj
  refine ⟨(Ideal.polynomialQuotientEquivQuotientPolynomial J).trans
    ((Ideal.quotEquivOfEq (ker_quotient_comp_eval₂RingHom_eq_map_C ι x b y hι hxy hb hsurj J hxJ hbJ).symm).trans
      (RingHom.quotientKerEquivOfSurjective hs2)), fun d => ?_⟩
  have : (C (Ideal.Quotient.mk J d) : (D ⧸ J)[X]) = (C d).map (Ideal.Quotient.mk J) := by simp
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, this, Ideal.polynomialQuotientEquivQuotientPolynomial_map_mk,
    Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  simp

theorem eq_zero_of_C_mul_eq_zero {R : Type*} [CommRing R] {a : R} (ha : ∀ c, a * c = 0 → c = 0) (q : R[X]) (hq : C a * q = 0) : q = 0 := by
  ext n
  have := congrArg (fun f => f.coeff n) hq
  simp only [coeff_C_mul, coeff_zero] at this
  simpa using ha _ this

theorem mem_map_of_mul_mem_map (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c)
    (hsurj : Function.Surjective (eval₂RingHom ι y)) (J : Ideal D) (hxJ : x ∈ J) (hbJ : b ∈ J)
    (h : D) (hh : ∀ c, h * c ∈ J → c ∈ J) : ∀ z : D', ι h * z ∈ J.map ι → z ∈ J.map ι := by
  obtain ⟨e, he⟩ := exists_ringEquiv_polynomial_quotient ι x b y hι hxy hb hsurj J hxJ hbJ
  intro z hz
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hz ⊢
  have ha : ∀ c : D ⧸ J, Ideal.Quotient.mk J h * c = 0 → c = 0 := by
    intro c hc
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hc
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hh c hc)
  have h1 : C (Ideal.Quotient.mk J h) * e.symm (Ideal.Quotient.mk _ z) = 0 := by
    apply e.injective
    rw [map_mul, he, RingEquiv.apply_symm_apply, ← map_mul, hz, map_zero]
  have h2 := eq_zero_of_C_mul_eq_zero ha _ h1
  have : Ideal.Quotient.mk (J.map ι) z = e 0 := by rw [← h2, RingEquiv.apply_symm_apply]
  rw [this, map_zero]

theorem isRegularRing_quotient_map (hι : Function.Injective ι) (hxy : ι x * y = ι b) (hb : ∀ c, x ∣ b * c → x ∣ c)
    (hsurj : Function.Surjective (eval₂RingHom ι y)) (J : Ideal D) (hxJ : x ∈ J) (hbJ : b ∈ J)
    [IsRegularRing (D ⧸ J)] : IsRegularRing (D' ⧸ J.map ι) := by
  obtain ⟨e, -⟩ := exists_ringEquiv_polynomial_quotient ι x b y hι hxy hb hsurj J hxJ hbJ
  exact IsRegularRing.of_ringEquiv e
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence

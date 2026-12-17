import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.GaussNorm
import Mathlib.FieldTheory.KummerExtension
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0)

theorem norm_eq {K : IntermediateField k Ω} {n : ℕ} (hn : n.Prime) {b : Ω} (hpow : b ^ n ∈ K) (hd : 0 < LocalUniformization.dist w b K)
    {h : Ω} (hh : h ∈ K) : w (b - h) ^ n = w (h ^ n - b ^ n) := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_root (k := k) (Ω := Ω) n hn.pos
  have h1 := congrArg (fun q => eval h q) (X_pow_sub_C_eq_prod hζ hn.pos (rfl : b ^ n = b ^ n))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at h1
  rw [h1, map_prod, Finset.prod_congr rfl (fun i _ => by
    rw [Valuation.map_sub_swap, wild_inv w hn hpow hd (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hh]),
    Finset.prod_const, Finset.card_range]

omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] in
theorem map_polynomial {K : IntermediateField k Ω} {n : ℕ} (hn : 0 < n) {ζ b h c : Ω} (hζ : IsPrimitiveRoot ζ n) (hpow : b ^ n ∈ K)
    (hh : h ∈ K) (hc : c ∈ K) (hc0 : c ≠ 0) :
    (polynomial n (⟨b ^ n, hpow⟩ : K) ⟨h, hh⟩ ⟨c, hc⟩).map (algebraMap K Ω) =
      ∏ i ∈ Finset.range n, (X - C ((ζ ^ i * b - h) / c)) := by
  have h1 := congrArg (fun q => q.comp (C h + C c * X)) (X_pow_sub_C_eq_prod hζ hn (rfl : b ^ n = b ^ n))
  simp only [sub_comp, pow_comp, X_comp, C_comp, prod_comp] at h1
  have h2 : (polynomial n (⟨b ^ n, hpow⟩ : K) ⟨h, hh⟩ ⟨c, hc⟩).map (algebraMap K Ω) =
      C (c⁻¹ ^ n) * ((C h + C c * X) ^ n - C (b ^ n)) := by
    simp only [polynomial, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_C, map_X]
    rfl
  rw [h2, h1, Finset.prod_congr rfl (fun i _ => (by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, C_sub]; ring :
      C h + C c * X - C (ζ ^ i * b) = C c * (X - C ((ζ ^ i * b - h) / c)))),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow,
    inv_mul_cancel₀ hc0, one_pow, C_1, one_mul]

omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] in
theorem derivative_eval_eq {b c : Ω} (hc0 : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    c⁻¹ ^ n * ((n : Ω) * b ^ (n - 1) * c) = n * b ^ (n - 1) / c ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [inv_pow, pow_succ, eq_div_iff (pow_ne_zero _ hc0)]
  field_simp

theorem estimate_of_minimal (p : ℕ) : minimalPolynomial (k := k) w p := by
  intro n K b hb h c hP
  obtain ⟨hh, hc, hc0, hle⟩ := hP
  have hn := hb.prime
  have hbK : b ∉ K := not_mem_of_dist w hb.dist
  have hb0 : b ≠ 0 := fun h0 => hbK (h0 ▸ K.zero_mem)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ n := let ⟨_, hz⟩ := exists_primitive_root (k := k) (Ω := Ω) n hn.pos; ⟨_, hz⟩
  have hmap := map_polynomial hn.pos hζ hb.pow hh hc hc0
  set g := polynomial n (⟨b ^ n, hb.pow⟩ : K) ⟨h, hh⟩ ⟨c, hc⟩ with hg
  have hc0' : (⟨c, hc⟩ : K) ≠ 0 := fun h0 => hc0 (congrArg Subtype.val h0)
  have hz : h + c * ((b - h) / c) = b := by rw [mul_div_cancel₀ _ hc0]; ring
  have hmon : g.Monic := by
    rw [← monic_map_iff (f := algebraMap K Ω), hmap]; exact monic_prod_X_sub_C _ _
  have hdeg : g.natDegree = n := by
    rw [← natDegree_map (algebraMap K Ω), hmap, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hroot : aeval ((b - h) / c) g = 0 := by
    simp only [hg, polynomial, map_mul, map_sub, map_pow, map_add, aeval_C, aeval_X]
    change c⁻¹ ^ n * ((h + c * ((b - h) / c)) ^ n - b ^ n) = 0
    rw [hz, sub_self, mul_zero]
  have hint : HasIntegralCoeffs w g := fun i => by
    have h1 := coeff_prod_le w 1 (fun _ => 1) ((Finset.range n).val.map fun i => (ζ ^ i * b - h) / c) (fun β hβ => by
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hβ
      refine ⟨le_rfl, ?_⟩
      rw [map_div₀, wild_inv w hn hb.pow hb.dist (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hh]
      exact div_le_one_of_le₀ hle zero_le) i
    rw [Multiset.map_map, Multiset.map_map] at h1
    have e : (g.coeff i : Ω) = (g.map (algebraMap K Ω)).coeff i := by rw [coeff_map]; rfl
    rw [e, hmap, Finset.prod_eq_multiset_prod]
    simpa using h1
  refine ⟨?_, hint, hmon, hdeg, ?_, ?_⟩
  · symm
    refine minpoly.unique K _ hmon hroot fun q hq hq0 => ?_
    have h1 : aeval b (q.comp (C (⟨c, hc⟩ : K)⁻¹ * (X - C (⟨h, hh⟩ : K)))) = 0 := by
      rw [aeval_comp]
      simp only [map_mul, map_sub, aeval_C, aeval_X]
      change aeval (c⁻¹ * (b - h)) q = 0
      rw [inv_mul_eq_div]; exact hq0
    have hl : (C (⟨c, hc⟩ : K)⁻¹ * (X - C (⟨h, hh⟩ : K))).natDegree = 1 := by
      rw [natDegree_C_mul (inv_ne_zero hc0'), natDegree_X_sub_C]
    have h2 : q.comp (C (⟨c, hc⟩ : K)⁻¹ * (X - C (⟨h, hh⟩ : K))) ≠ 0 := fun h0 => by
      have h3 := congrArg natDegree h0
      rw [natDegree_comp, hl, mul_one, natDegree_zero] at h3
      have h4 := eq_C_of_natDegree_eq_zero h3
      rw [h4, C_comp] at h0
      rw [h0] at h4
      exact hq.ne_zero h4
    have h3 := natDegree_le_of_dvd (minpoly.dvd K b h1) h2
    rw [minpoly_root_eq K hn hbK hb.pow, natDegree_X_pow_sub_C, natDegree_comp, hl, mul_one] at h3
    rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hq.ne_zero, hdeg]
    exact_mod_cast h3
  · have hder : derivative g = C ((⟨c, hc⟩ : K)⁻¹ ^ n) *
        (C ((n : ℕ) : K) * (C (⟨h, hh⟩ : K) + C (⟨c, hc⟩ : K) * X) ^ (n - 1) * C (⟨c, hc⟩ : K)) := by
      rw [hg]; unfold polynomial
      rw [derivative_C_mul, derivative_sub, derivative_C, sub_zero, derivative_pow, derivative_add, derivative_C, zero_add,
        derivative_C_mul, derivative_X, mul_one]
    rw [hder]
    simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, map_natCast]
    change c⁻¹ ^ n * ((n : Ω) * (h + c * ((b - h) / c)) ^ (n - 1) * c) = _
    rw [hz, derivative_eval_eq hc0 hn.pos]
  · have : (n : Ω) ≠ 0 := by
      have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
      exact Nat.cast_ne_zero.2 hn.ne_zero
    exact div_ne_zero (mul_ne_zero this (pow_ne_zero _ hb0)) (pow_ne_zero _ hc0)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension

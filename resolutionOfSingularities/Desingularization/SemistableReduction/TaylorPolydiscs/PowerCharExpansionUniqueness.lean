import Desingularization.SemistableReduction.TaylorPolydiscs.UnitriangularSystem
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H] (p : ℕ) [Fact p.Prime] [CharP H p]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)
  (hφ0 : ∀ x, constantCoeff (φ x) = x) (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφ0

lemma coeff_phi_sum_mul_pow_char_pow (a : ℕ) (z : (Fin j → Fin (p ^ a)) → H) (J : Fin j → Fin (p ^ a)) :
    coeff (boxIndexToFinsupp J) (φ (∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a)) =
      ∑ I, coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))) * z I ^ p ^ a := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_pow, coeff_mul_pow_char_pow p a _ _ _ (fun m => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt),
    hφ0]

include hφf

lemma norm_pow_le_of_eq_sum_mul_pow_char_pow {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ) (x : H)
    (z : (Fin j → Fin (p ^ a)) → H) (hx : x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a) :
    ∀ I, ‖z I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by
  have hB : 0 ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by positivity
  intro I
  rw [← norm_pow]
  refine norm_le_of_unitriangular_system (fun I J => coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))))
    (fun I J h m => ?_) (fun I => (supportedBelowWithLeadingOne_phi_prod_pow f φ hφf I).2)
    (fun I J => norm_coeff_phi_prod_pow_le_one f φ hφf hf I _) (fun I => z I ^ p ^ a) hB (fun J => ?_) I
  · have := (supportedBelowWithLeadingOne_phi_prod_pow f φ hφf I).1 _ h m
    rwa [boxIndexToFinsupp_apply, boxIndexToFinsupp_apply] at this
  · rw [← coeff_phi_sum_mul_pow_char_pow p f φ hφ0, ← hx]
    have h1 := hφν x (boxIndexToFinsupp J)
    have hd : (boxIndexToFinsupp J).degree ≤ j * p ^ a := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ m, boxIndexToFinsupp J m ≤ ∑ _m : Fin j, p ^ a :=
            Finset.sum_le_sum fun m _ => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt.le
        _ = j * p ^ a := by simp
    have hνd : 0 < ν ^ (boxIndexToFinsupp J).degree := pow_pos hν0 _
    calc ‖coeff (boxIndexToFinsupp J) (φ x)‖ ≤ ‖x‖ / ν ^ (boxIndexToFinsupp J).degree := by rw [le_div_iff₀ hνd]; exact h1
      _ = ν⁻¹ ^ (boxIndexToFinsupp J).degree * ‖x‖ := by rw [inv_pow, div_eq_inv_mul]
      _ ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_inv₀ hν0 |>.2 hν1) hd)
            (norm_nonneg _)

lemma eq_of_sum_mul_pow_char_pow_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ)
    (z z' : (Fin j → Fin (p ^ a)) → H)
    (h : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z' I ^ p ^ a) :
    z = z' := by
  have h0 : (0 : H) = ∑ I, (∏ m, f m ^ (I m : ℕ)) * (z I - z' I) ^ p ^ a := by
    simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  funext I
  have := norm_pow_le_of_eq_sum_mul_pow_char_pow p f φ hφ0 hφf hν0 hν1 hf hφν a 0 (fun I => z I - z' I) h0 I
  rw [norm_zero, mul_zero] at this
  have h2 : ‖z I - z' I‖ ^ p ^ a = 0 := le_antisymm this (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero a
    (Fact.out : p.Prime).ne_zero) |>.1 h2))

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

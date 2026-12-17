import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {N : ℕ}

theorem exists_natCast_mul_eq_expand_sub_pow (F : IntMvPolynomial N) : ∃ G : IntMvPolynomial N, (p : IntMvPolynomial N) * G = expand p F - F ^ p := by
  let φ : IntMvPolynomial N →+* MvPolynomial (Fin N) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p))
  have hker : RingHom.ker φ = Ideal.span {(p : IntMvPolynomial N)} := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton]
    simp
  have h : expand p F - F ^ p ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_pow]
    have : φ (expand p F) = expand p (φ F) := by simp [φ, map_expand]
    rw [this, MvPolynomial.expand_zmod, sub_self]
  rw [hker, Ideal.mem_span_singleton'] at h
  obtain ⟨G, hG⟩ := h
  exact ⟨G, by rw [← hG, mul_comm]⟩

noncomputable def frobeniusDefect (F : IntMvPolynomial N) : IntMvPolynomial N := Classical.choose (exists_natCast_mul_eq_expand_sub_pow p F)

theorem natCast_mul_delta (F : IntMvPolynomial N) : (p : IntMvPolynomial N) * frobeniusDefect p F = expand p F - F ^ p :=
  Classical.choose_spec (exists_natCast_mul_eq_expand_sub_pow p F)

theorem natCast_ne_zero : (p : IntMvPolynomial N) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

theorem eq_delta_of_natCast_mul_eq {F G : IntMvPolynomial N} (h : (p : IntMvPolynomial N) * G = expand p F - F ^ p) : G = frobeniusDefect p F :=
  mul_left_cancel₀ (natCast_ne_zero p) (by rw [h, natCast_mul_delta])

theorem expand_eq_pow_add_natCast_mul_delta (F : IntMvPolynomial N) : expand p F = F ^ p + p * frobeniusDefect p F := by
  rw [natCast_mul_delta]; ring

theorem delta_mul (x y : IntMvPolynomial N) :
    frobeniusDefect p (x * y) = x ^ p * frobeniusDefect p y + y ^ p * frobeniusDefect p x + p * frobeniusDefect p x * frobeniusDefect p y := by
  symm; apply eq_delta_of_natCast_mul_eq
  rw [map_mul, expand_eq_pow_add_natCast_mul_delta p x, expand_eq_pow_add_natCast_mul_delta p y]; ring

theorem exists_delta_add_eq (x y : IntMvPolynomial N) : ∃ r : IntMvPolynomial N, frobeniusDefect p (x + y) = frobeniusDefect p x + frobeniusDefect p y - x * y * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out x y
  refine ⟨r, (eq_delta_of_natCast_mul_eq p ?_).symm⟩
  rw [map_add, expand_eq_pow_add_natCast_mul_delta p x, expand_eq_pow_add_natCast_mul_delta p y, hr]; ring

theorem delta_natCast_self : frobeniusDefect p (p : IntMvPolynomial N) = 1 - (p : IntMvPolynomial N) ^ (p - 1) := by
  symm; apply eq_delta_of_natCast_mul_eq
  have h1 : (p : IntMvPolynomial N) * (p : IntMvPolynomial N) ^ (p - 1) = (p : IntMvPolynomial N) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  rw [map_natCast, mul_sub, h1]; ring

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

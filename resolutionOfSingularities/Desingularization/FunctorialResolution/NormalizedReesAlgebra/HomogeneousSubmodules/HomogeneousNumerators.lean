import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MinimalPrimeComponents
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.HomogeneousNumerators
universe u

section

open MvPolynomial

section

variable {A K L : Type u} [CommRing A] [CommRing K] [CommRing L] [Algebra A K] [Algebra A L]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverSubmodule_map (φ : K →ₐ[A] L) {P : Submodule A K} {z : K} (hz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule P z) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (P.map φ.toLinearMap) (φ z) := by
  refine hz.elim fun n hn => hn.elim fun a ha => ⟨n, fun i => φ (a i), fun i => ?_, ?_⟩
  · rw [← Submodule.map_pow]; exact Submodule.mem_map_of_mem (ha.1 i)
  · have := congrArg φ ha.2
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_eq_pow_mul_of_mem_span_mul_pow {E : K} {N : Submodule A K} :
    ∀ (i : ℕ) {w : K}, w ∈ (Submodule.span A {E} * N) ^ i → ∃ d ∈ N ^ i, w = E ^ i * d
  | 0, w, hw => ⟨w, by rw [pow_zero] at hw ⊢; exact hw, by rw [pow_zero, one_mul]⟩
  | i + 1, w, hw => by
    rw [pow_succ] at hw
    refine Submodule.mul_induction_on hw (fun w1 h1 w2 h2 => ?_) (fun x y hx hy => ?_)
    · refine (exists_eq_pow_mul_of_mem_span_mul_pow i h1).elim fun d1 hd1 => (Submodule.mem_span_singleton_mul.mp h2).elim
        fun d2 hd2 => ⟨d1 * d2, ?_, ?_⟩
      · rw [pow_succ]; exact Submodule.mul_mem_mul hd1.1 hd2.1
      · rw [hd1.2, ← hd2.2]; ring
    · exact hx.elim fun d hd => hy.elim fun d' hd' =>
        ⟨d + d', Submodule.add_mem _ hd.1 hd'.1, by rw [hd.2, hd'.2]; ring⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverSubmodule_inv_mul {N : Submodule A K} (u : Kˣ) {z : K}
    (hz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.span A {(u : K)} * N) z) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N (((u⁻¹ : Kˣ) : K) * z) := by
  refine hz.elim fun n hn => hn.elim fun c hc => ?_
  have H : ∀ i, ∃ d, d ∈ N ^ i ∧ c i = (u : K) ^ i * d := fun i =>
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_eq_pow_mul_of_mem_span_mul_pow i (hc.1 i)).elim fun d hd => ⟨d, hd.1, hd.2⟩
  choose d hd using H
  refine ⟨n, d, fun i => (hd i).1, ?_⟩
  have key : ∀ i, ((u⁻¹ : Kˣ) : K) ^ i * (u : K) ^ i = 1 := fun i => by
    rw [← mul_pow, Units.inv_mul, one_pow]
  have h2 := congrArg (fun w => ((u⁻¹ : Kˣ) : K) ^ (n + 1) * w) hc.2
  simp only [mul_zero, mul_add, Finset.mul_sum] at h2
  rw [← h2]
  congr 1
  · rw [mul_pow]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [(hd (i + 1)).2, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
    linear_combination (-(d (i + 1) * z ^ (n - i) * ((u⁻¹ : Kˣ) : K) ^ (n - i))) * key (i + 1)

end

variable {A : Type u} [CommRing A] {r : ℕ}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isIntegral_of_integralOverSubmodule (NS : Submodule A (MvPolynomial (Fin r) A)) {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap NS) x) : IsIntegral (MvPolynomial (Fin r) A) x := by
  classical
  refine hx.elim fun n hn => hn.elim fun a ha => ?_
  have H : ∀ i, ∃ b : MvPolynomial (Fin r) A, algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b = a i := fun i => by
    have := ha.1 i
    rw [← Submodule.map_pow] at this
    exact (Submodule.mem_map.mp this).elim fun b hb => ⟨b, hb.2⟩
  choose b hb using H
  refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (b (i + 1)) * Polynomial.X ^ (n - i),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, ← ha.2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hb]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.constant_mem_nonZeroDivisors {e : A} (he : e ∈ nonZeroDivisors A) :
    (C e : MvPolynomial (Fin r) A) ∈ nonZeroDivisors (MvPolynomial (Fin r) A) :=
  mem_nonZeroDivisors_iff_right.mpr fun g hg => by
    ext n
    have := congrArg (coeff n) hg
    rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_zero_apply] at this
    rw [MvPolynomial.coeff_zero_apply]
    exact (mem_nonZeroDivisors_iff.mp he).1 _ this

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_homogeneous_numerator_of_integral [IsNoetherianRing A] [IsReduced A] (NS : Submodule A (MvPolynomial (Fin r) A))
    (hNS : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed NS) {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap NS) x) :
    ∃ (e : A) (p : MvPolynomial (Fin r) A), e ∈ nonZeroDivisors A ∧
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p ∧
      ∀ a, ∃ y, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap NS) y ∧
        algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * y =
          algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (monomial a (p.coeff a)) := by
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_nonZeroDivisor_mul_eq_polynomial_of_isIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isIntegral_of_integralOverSubmodule NS hx)).elim fun e he => he.2.elim fun f hf => ?_
  refine ⟨e, f, he.1, hf, fun a => ?_⟩
  let u : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)ˣ := (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (⟨C e, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.constant_mem_nonZeroDivisors he.1⟩ : nonZeroDivisors (MvPolynomial (Fin r) A))).unit
  have hu : (u : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) := rfl
  have h3 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.span A {C e} * NS) f := by
    refine hx.elim fun n hn => hn.elim fun a ha => ?_
    have H : ∀ i, ∃ b, b ∈ NS ^ i ∧ algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b = a i := fun i => by
      have := ha.1 i
      rw [← Submodule.map_pow] at this
      exact (Submodule.mem_map.mp this).elim fun b hb => ⟨b, hb.1, hb.2⟩
    choose b hb using H
    refine ⟨n, fun i => C e ^ i * b i, fun i => ?_, ?_⟩
    · rw [mul_pow]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) i) (hb i).1
    · refine IsFractionRing.injective (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ?_
      have E := congrArg (fun w => algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) ^ (n + 1) * w) ha.2
      simp only [mul_zero, mul_add, Finset.mul_sum] at E
      rw [map_zero, ← E, map_add, map_pow, ← hf, mul_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_mul, map_pow, map_pow, (hb (i + 1)).2, ← hf, mul_pow,
        show n + 1 = (i + 1) + (n - i) by omega, pow_add]
      ring
  have hCe : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (Submodule.span A {(C e : MvPolynomial (Fin r) A)}) := by
    rw [C_apply]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_monomial _ _
  have h4 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverPowers_monomial_of_isMonomialClosed _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul hCe hNS) h3 a
  have h5 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverSubmodule_map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) h4
  rw [Submodule.map_mul, Submodule.map_span, Set.image_singleton] at h5
  refine ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverSubmodule_inv_mul u (by rw [hu]; exact h5), ?_⟩
  rw [← hu, Units.mul_inv_cancel_left]
  rfl

end

section

open MvPolynomial

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_homogeneous_numerator : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataMonomialDecomposition.{u} := by
  intro k _ _ A _ _ _ _ r 𝔠 𝔞 IS 𝔡 d Q hQ ν x hx
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hmap : Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial 𝔠 𝔞 𝔡 d ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal IS ^ ν.2) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2 := by
    change Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) _ = _
    rw [map_mul, map_pow, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal]
  have hNS : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial 𝔠 𝔞 𝔡 d ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal IS ^ ν.2) :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_pow (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_weightedCenterPolynomial _ _ _ _) _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_pow (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) _)
  have hx' := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).mp hx
  rw [← hmap] at hx'
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.exists_homogeneous_numerator_of_integral _ hNS hx').elim fun e he => he.elim fun p hp => ⟨e, p, hp.1, hp.2.1, fun a _ => ?_⟩
  refine (hp.2.2 a).elim fun y hy => ⟨y, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν y).mpr (by rw [← hmap]; exact hy.1), hy.2⟩

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.HomogeneousNumerators

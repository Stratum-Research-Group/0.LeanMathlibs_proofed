import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.WeierstrassFactorization
open PowerSeries

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isUnit_weierstrass_quotient {A : Type*} [CommRing A] {I : Ideal A} (hI : I ≤ Ideal.jacobson ⊥)
    {g q : PowerSeries A} {r : Polynomial A} (hg : PowerSeries.map (Ideal.Quotient.mk I) g ≠ 0)
    (H : (PowerSeries.X ^ (PowerSeries.map (Ideal.Quotient.mk I) g).order.toNat).IsWeierstrassDivisionAt
      g q r I) : IsUnit q := by
  set n := (PowerSeries.map (Ideal.Quotient.mk I) g).order.toNat with hn
  have hord : ((n : ℕ) : ℕ∞) = (PowerSeries.map (Ideal.Quotient.mk I) g).order :=
    PowerSeries.coe_toNat_order hg
  have hlow : ∀ i < n, PowerSeries.coeff i g ∈ I := by
    intro i hi
    have : PowerSeries.coeff i (PowerSeries.map (Ideal.Quotient.mk I) g) = 0 :=
      PowerSeries.coeff_of_lt_order _ (by rw [← hord]; exact_mod_cast hi)
    rw [PowerSeries.coeff_map] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hr : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt H.degree_lt
  have e := congrArg (PowerSeries.coeff n) H.eq_mul_add
  rw [PowerSeries.coeff_X_pow_self, map_add, Polynomial.coeff_coe, hr, add_zero,
    PowerSeries.coeff_mul] at e
  have hmod : Ideal.Quotient.mk I 1 =
      Ideal.Quotient.mk I (PowerSeries.coeff n g * PowerSeries.coeff 0 q) := by
    rw [e, map_sum]
    rw [Finset.sum_eq_single (⟨n, 0⟩ : ℕ × ℕ)]
    · intro p hp hne
      have h1 : p.1 < n := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rcases Nat.lt_or_ge p.1 n with h | h
        · exact h
        · exfalso; apply hne; ext <;> simp only <;> omega
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hlow _ h1), zero_mul]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  have hmem : PowerSeries.coeff n g * PowerSeries.coeff 0 q - 1 ∈ (⊥ : Ideal A).jacobson :=
    hI (Ideal.Quotient.eq.mp hmod.symm)
  have hu : IsUnit (PowerSeries.coeff n g * PowerSeries.coeff 0 q) := by
    have := (Ideal.mem_jacobson_bot.mp hmem) 1
    simpa using this
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact isUnit_of_mul_isUnit_right hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_weierstrass_factorization {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {g : PowerSeries A}
    (hg : PowerSeries.map (Ideal.Quotient.mk I) g ≠ 0) (H : g.IsWeierstrassDivisorAt I) :
    ∃ (P : Polynomial A) (u : PowerSeries A), P.Monic ∧
      P.natDegree = (PowerSeries.map (Ideal.Quotient.mk I) g).order.toNat ∧
      (∀ i < P.natDegree, P.coeff i ∈ I) ∧ g = ↑P * u := by
  set n := (PowerSeries.map (Ideal.Quotient.mk I) g).order.toNat with hn
  have hD := H.isWeierstrassDivisionAt_div_mod (PowerSeries.X ^ n)
  set q := H.div (PowerSeries.X ^ n)
  set r := H.mod (PowerSeries.X ^ n)
  have hq : IsUnit q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isUnit_weierstrass_quotient (IsAdicComplete.le_jacobson_bot I) hg hD
  have hdeg : r.degree < n := hD.degree_lt
  have hmon : (Polynomial.X ^ n - r).Monic := Polynomial.monic_X_pow_sub hdeg
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hg (by rw [Subsingleton.elim g 0, map_zero])
  have hnat : (Polynomial.X ^ n - r).natDegree = n := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hcoe : ((Polynomial.X ^ n - r : Polynomial A) : PowerSeries A) = g * q := by
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, hD.eq_mul_add]
    ring
  have hrI : ∀ i < n, r.coeff i ∈ I := by
    intro i hi
    have hdvd : PowerSeries.X ^ n ∣ PowerSeries.map (Ideal.Quotient.mk I) g :=
      PowerSeries.X_pow_order_dvd
    have hr' : (r : PowerSeries A) = PowerSeries.X ^ n - g * q := by
      rw [hD.eq_mul_add]; ring
    have h2 : PowerSeries.X ^ n ∣ PowerSeries.map (Ideal.Quotient.mk I) (r : PowerSeries A) := by
      rw [hr', map_sub, map_mul, map_pow, PowerSeries.map_X]
      exact dvd_sub (dvd_refl _) (Dvd.dvd.mul_right hdvd _)
    have h3 := PowerSeries.X_pow_dvd_iff.mp h2 i hi
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  refine ⟨Polynomial.X ^ n - r, ↑hq.unit⁻¹, hmon, hnat, ?_, ?_⟩
  · intro i hi
    rw [hnat] at hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), zero_sub]
    exact I.neg_mem (hrI i hi)
  · rw [hcoe, mul_assoc, IsUnit.mul_val_inv, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_polynomial_coe {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (φ : PowerSeries A →ₐ[A] B) (P : Polynomial A) :
    φ ↑P = Polynomial.aeval (φ PowerSeries.X) P := by
  have h : φ.comp (Polynomial.coeToPowerSeries.algHom (R := A) A) = Polynomial.aeval (φ PowerSeries.X) :=
    Polynomial.algHom_ext (by simp)
  have := congrArg (fun ψ : Polynomial A →ₐ[A] B => ψ P) h
  simpa using this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.WeierstrassFactorization

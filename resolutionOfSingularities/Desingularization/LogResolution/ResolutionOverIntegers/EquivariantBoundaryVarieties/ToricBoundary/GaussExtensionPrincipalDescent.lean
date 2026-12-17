import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussLemmaDivisibility
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem exists_eq_C_mul_reduction_ne_zero_of_mul_eq_C_mul (R : Subalgebra k K) [IsLocalRing R] [IsIntegrallyClosed R] [IsFractionRing R K]
    (a c D : MvPolynomial (Fin j) R) (f : R) (hf : f ≠ 0) (h : a * c = MvPolynomial.C f * D)
    (hD : reduction R D ≠ 0) :
    ∃ g : R, ∃ a' : MvPolynomial (Fin j) R, reduction R a' ≠ 0 ∧ a = MvPolynomial.C g * a' := by
  classical
  choose Z hZ using dvd_coeff_mul_coeff_of_mul_eq_C_mul R a c D f hf h
  obtain ⟨γ, hγ⟩ := exists_isUnit_coeff_of_reduction_ne_zero R hD
  have hsum : D.coeff γ * f = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal γ, Z p.1 p.2) * f := by
    have e := congrArg (fun P => P.coeff γ) h
    rw [coeff_mul, coeff_C_mul] at e
    rw [mul_comm, ← e, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => (hZ p.1 p.2).symm)
  have hsum' := mul_right_cancel₀ hf hsum
  obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.HasAntidiagonal.antidiagonal γ, IsUnit (Z p.1 p.2) := by
    by_contra hn
    push Not at hn
    have H : D.coeff γ ∈ maximalIdeal R := by
      rw [hsum']
      exact Ideal.sum_mem _ (fun q hq => (mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hn q hq)))
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 H) hγ
  set α0 := p.1
  set β0 := p.2
  have ha0 : a.coeff α0 ≠ 0 := by
    intro h0
    have e := hZ α0 β0
    rw [h0, zero_mul] at e
    exact hp.ne_zero ((mul_eq_zero.1 e).resolve_right hf)
  let q : (Fin j →₀ ℕ) → R := fun α => Z α β0 * ↑hp.unit⁻¹
  have key : ∀ α, a.coeff α0 * q α = a.coeff α := by
    intro α
    have e1 : a.coeff α0 * Z α β0 * f = a.coeff α * Z α0 β0 * f := by
      rw [mul_assoc, hZ, mul_assoc, hZ]; ring
    have e2 := mul_right_cancel₀ hf e1
    change a.coeff α0 * (Z α β0 * ↑hp.unit⁻¹) = _
    rw [← mul_assoc, e2, mul_assoc, hp.mul_val_inv, mul_one]
  have hq1 : q α0 = 1 := hp.mul_val_inv
  let a' : MvPolynomial (Fin j) R := ∑ α ∈ a.support, MvPolynomial.monomial α (q α)
  have hcoef : ∀ α, a'.coeff α = q α := by
    intro α
    simp only [a', coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hα
    · rfl
    · push Not at hα
      have e := key α
      rw [hα] at e
      exact ((mul_eq_zero.1 e).resolve_left ha0).symm
  refine ⟨a.coeff α0, a', fun h0 => ?_, ?_⟩
  · have e := congrArg (fun P => P.coeff α0) h0
    simp only [reduction, coeff_map, hcoef, hq1, map_one, MvPolynomial.coeff_zero_apply] at e
    exact one_ne_zero e
  · ext α
    rw [coeff_C_mul, hcoef, key]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent MvPolynomial IsLocalRing
universe u

theorem gaussExtensionPrincipalDescent (k : Type u) [CommRing k] : GaussDescent.GaussExtensionPrincipalDescent k := by
  intro K _ _ _ j R hloc _ hIC hFR x hx _ hf
  obtain ⟨f₀, hf₀R, hf₀0, hrad⟩ := hf
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨-, n, hn⟩ := hrad
  obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨c, d, hd, hrc⟩ := r.2
  set F : R := ⟨f₀, hf₀R⟩
  have hF : F ^ n ≠ 0 := pow_ne_zero _ (fun h0 => hf₀0 (congrArg Subtype.val h0))
  have hpoly : a * c = MvPolynomial.C (F ^ n) * (d * b) := by
    apply evalPolynomial_injective R
    have hb' := evalPolynomial_ne_zero_of_reduction_ne_zero R hb
    have hd' := evalPolynomial_ne_zero_of_reduction_ne_zero R hd
    rw [map_mul, map_mul, map_mul, evalPolynomial_C]
    have e : ((F ^ n : R) : K) = f₀ ^ n := by simp [F]
    rw [e, map_pow, ← hr, hrc]
    field_simp
  obtain ⟨g, a', ha', rfl⟩ := exists_eq_C_mul_reduction_ne_zero_of_mul_eq_C_mul R a c (d * b) (F ^ n) hF hpoly
    (by rw [map_mul]; exact mul_ne_zero hd hb)
  refine ⟨g, g.2, evalPolynomial R a' / evalPolynomial R b, isUnitIn_gaussPoint_div R ha' hb, ?_⟩
  rw [map_mul, evalPolynomial_C]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

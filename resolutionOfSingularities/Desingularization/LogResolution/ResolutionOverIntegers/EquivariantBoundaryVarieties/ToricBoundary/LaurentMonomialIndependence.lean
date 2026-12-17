import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem unitMonomial_mul_unitMonomial_const_eq_prod_pow {K' : Type u} [Field K'] {l : ℕ} (t : Fin l → K'ˣ) (d : Fin l → ℤ) (M : ℕ)
    (hM : ∀ j, 0 ≤ d j + M) :
    unitMonomial t d * unitMonomial t (fun _ => (M : ℤ)) = ∏ j, (t j : K') ^ (d j + M).toNat := by
  rw [← unitMonomial_add]
  unfold unitMonomial
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Units.val_zpow_eq_zpow_val]
  have hj : ((d + fun _ => (M : ℤ)) : Fin l → ℤ) j = (((d j + M).toNat : ℕ) : ℤ) := by
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (hM j)]
  rw [hj, zpow_natCast]

theorem laurentMonomialsLinearIndependent : LaurentMonomialsLinearIndependent.{u} := by
  intro K K' _ _ _ l t ht D c hsum
  classical
  set M : ℕ := ∑ d ∈ D, ∑ j, (d j).natAbs with hMdef
  have hM : ∀ d ∈ D, ∀ j, 0 ≤ d j + M := by
    intro d hd j
    have h1 : (d j).natAbs ≤ ∑ j, (d j).natAbs :=
      Finset.single_le_sum (f := fun j => (d j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, (d j).natAbs ≤ M :=
      Finset.single_le_sum (f := fun d : Fin l → ℤ => ∑ j, (d j).natAbs)
        (fun _ _ => Nat.zero_le _) hd
    have h3 : -(d j) ≤ ((d j).natAbs : ℤ) := by omega
    have h4 : ((d j).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1.trans h2
    linarith
  let ν : (Fin l → ℤ) → (Fin l →₀ ℕ) :=
    fun d => Finsupp.equivFunOnFinite.symm (fun j => (d j + M).toNat)
  have hν : ∀ d ∈ D, ∀ d' ∈ D, ν d = ν d' → d = d' := by
    intro d hd d' hd' h
    funext j
    have hj := congrArg (fun f : Fin l →₀ ℕ => f j) h
    simp only [ν, Finsupp.coe_equivFunOnFinite_symm] at hj
    have a1 := Int.toNat_of_nonneg (hM d hd j)
    have a2 := Int.toNat_of_nonneg (hM d' hd' j)
    omega
  set P : MvPolynomial (Fin l) K := ∑ d ∈ D, MvPolynomial.monomial (ν d) (c d) with hP
  have hPz : MvPolynomial.aeval (fun i => (t i : K')) P = 0 := by
    rw [hP, map_sum]
    have hterm : ∀ d ∈ D,
        MvPolynomial.aeval (fun i => (t i : K')) (MvPolynomial.monomial (ν d) (c d)) =
          algebraMap K K' (c d) * unitMonomial t d * unitMonomial t (fun _ => (M : ℤ)) := by
      intro d hd
      rw [MvPolynomial.aeval_monomial, mul_assoc, unitMonomial_mul_unitMonomial_const_eq_prod_pow t d M (hM d hd)]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp [ν]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, zero_mul]
  have hP0 : P = 0 := ht.eq_zero_of_aeval_eq_zero P hPz
  intro d0 hd0
  have hc := congrArg (MvPolynomial.coeff (ν d0)) hP0
  rw [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero_apply] at hc
  rw [Finset.sum_eq_single d0] at hc
  · simpa [MvPolynomial.coeff_monomial] using hc
  · intro d hd hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hne (hν d hd d0 hd0 h)
  · intro h
    exact absurd hd0 h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

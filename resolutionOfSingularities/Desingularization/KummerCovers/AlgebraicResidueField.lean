import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open IsLocalRing Polynomial

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
  [Q.LiesOver p]

theorem isAlgebraic_residueField_of_poly {a : S} {n : ℕ} (c : Fin (n + 1) → R) (hc : c (Fin.last n) ∉ p)
    (ha : ∑ k, algebraMap R S (c k) * a ^ (k : ℕ) ∈ Q) :
    IsAlgebraic p.ResidueField (algebraMap S Q.ResidueField a) := by
  refine ⟨∑ k : Fin (n + 1), C (algebraMap R p.ResidueField (c k)) * X ^ (k : ℕ), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f => AddMonoidAlgebra.coeff f n) h
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single (Fin.last n)] at h1
    · simp only [Fin.val_last, if_true] at h1
      exact hc (Ideal.algebraMap_residueField_eq_zero.1 h1)
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h => hk (Fin.ext (by simp [h]))
      simp [this]
    · simp
  · have h0 : algebraMap S Q.ResidueField (∑ k, algebraMap R S (c k) * a ^ (k : ℕ)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.2 ha
    rw [← h0]
    simp only [map_sum, map_mul, map_pow, aeval_C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S Q.ResidueField, aeval_X]

theorem isAlgebraic_residueField (h : ∀ a : S, IsAlgebraic p.ResidueField (algebraMap S Q.ResidueField a)) :
    Algebra.IsAlgebraic p.ResidueField Q.ResidueField := by
  constructor
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (S ⧸ Q) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have e : ∀ s : S, algebraMap (S ⧸ Q) Q.ResidueField (Ideal.Quotient.mk Q s) = algebraMap S Q.ResidueField s :=
    fun s => (IsScalarTower.algebraMap_apply S (S ⧸ Q) Q.ResidueField s).symm
  rw [e, e, div_eq_mul_inv]
  exact (h x).mul (h y).inv

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

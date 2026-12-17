import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRange
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRangeSupplement
universe u v

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.finite_of_pow_mem_range (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.EssFiniteType A B] (p : ℕ) (hp : 0 < p) (hall : ∀ x : B, x ^ p ∈ (algebraMap A B).range) :
    Module.Finite A B := by
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff A B).1 inferInstance
  have hrange : ∀ x : B, x ^ p ∈ Algebra.adjoin A (σ : Set B) := by
    intro x
    obtain ⟨a, ha⟩ := hall x
    rw [← ha]
    exact Subalgebra.algebraMap_mem _ a
  have htop : Algebra.adjoin A (σ : Set B) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    obtain ⟨t, ht, ⟨w, rfl⟩, hst⟩ := hσ s
    have hu : (↑w⁻¹ : B) = (↑w⁻¹ : B) ^ p * (w : B) ^ (p - 1) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hp
      simp only [Nat.zero_add, Nat.add_sub_cancel]
      rw [pow_succ, mul_assoc, mul_left_comm, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    have hs : s = s * w * (↑w⁻¹ : B) := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [hs, hu]
    exact Subalgebra.mul_mem _ hst (Subalgebra.mul_mem _ (hrange _) (Subalgebra.pow_mem _ ht _))
  have hft : Algebra.FiniteType A B := ⟨⟨σ, htop⟩⟩
  have hint : Algebra.IsIntegral A B := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha⟩ := hall x
    refine ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C a hp.ne', ?_⟩
    simp [Polynomial.eval₂_sub, ha]
  exact Algebra.finite_iff_isIntegral_and_finiteType.2 ⟨hint, hft⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRangeSupplement

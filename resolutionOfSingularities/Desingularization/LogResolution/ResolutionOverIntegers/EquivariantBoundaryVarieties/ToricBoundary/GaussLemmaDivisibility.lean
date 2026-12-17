import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussContentCoefficients
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem dvd_coeff_mul_coeff_of_mul_eq_C_mul (R : Subalgebra k K) [IsIntegrallyClosed R] [IsFractionRing R K]
    (a c D : MvPolynomial (Fin j) R) (f : R) (hf : f ≠ 0) (h : a * c = MvPolynomial.C f * D)
    (α β : Fin j →₀ ℕ) : ∃ z : R, z * f = a.coeff α * c.coeff β := by
  have hf' : (f : K) ≠ 0 := fun h0 => hf (Subtype.ext h0)
  have hIn : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 inferInstance
  have : IsIntegrallyClosedIn R.toSubring K := inferInstanceAs (IsIntegrallyClosedIn R K)
  have hx : (((a.coeff α : R) : K) * ((c.coeff β : R) : K)) / (f : K) ∈ R.toSubring := by
    by_contra hx
    obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    apply hxV
    have := coeff_mul_coeff_div_mem_of_coeff_mul_div_mem V (map (algebraMap R K) a) (map (algebraMap R K) c) (f : K) hf' (fun γ => by
      rw [← map_mul (map (algebraMap R K)) a c, h, map_mul, map_C, coeff_C_mul, coeff_map]
      have e : algebraMap R K f * algebraMap R K (D.coeff γ) / (f : K) = ((D.coeff γ : R) : K) := by
        change (f : K) * ((D.coeff γ : R) : K) / (f : K) = _
        field_simp
      rw [e]; exact hRV (D.coeff γ).2) α β
    simp only [coeff_map] at this
    exact this
  refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
  change ((a.coeff α : R) : K) * ((c.coeff β : R) : K) / (f : K) * (f : K) = ((a.coeff α : R) : K) * ((c.coeff β : R) : K)
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent

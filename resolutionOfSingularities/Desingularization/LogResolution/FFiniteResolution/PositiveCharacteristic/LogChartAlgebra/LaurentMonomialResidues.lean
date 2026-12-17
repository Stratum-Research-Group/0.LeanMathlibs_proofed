import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff (R : Subalgebra k K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_coe_iff_residue_ne_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_coe_iff, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem coe_mem_nonUnitsIn_iff (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonUnitsIn, Set.mem_ofPred_eq, isUnitIn_coe_iff, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem coe_mem_nonUnitsIn_iff_residue_eq_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ residue R x = 0 := by
  rw [coe_mem_nonUnitsIn_iff, residue_eq_zero_iff]

theorem nonUnitsIn_eq_image_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] :
    nonUnitsIn R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f; constructor
  · rintro ⟨hf, h⟩; exact ⟨⟨f, hf⟩, (coe_mem_nonUnitsIn_iff R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (coe_mem_nonUnitsIn_iff R x).2 hx

theorem spanIn_image_coe (R : Subalgebra k K) (T : Set R) :
    spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates

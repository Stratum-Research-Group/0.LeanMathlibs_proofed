import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtendIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

theorem mem_of_algebraMap_mem_gaussPoint {x : K} (h : algebraMap K (RationalFunctionField K j) x ∈ gaussPoint (j := j) R) : x ∈ R := by
  obtain ⟨a, b, hb, e⟩ := h
  obtain ⟨α, u, hu⟩ := exists_isUnit_coeff_of_reduction_ne_zero R hb
  have e2 : MvPolynomial.C x * MvPolynomial.map (algebraMap R K) b = MvPolynomial.map (algebraMap R K) a := by
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [map_mul, ← algebraMap_apply_eq_algebraMap_C, e, ← evalPolynomial_eq_algebraMap_map, ← evalPolynomial_eq_algebraMap_map, div_mul_cancel₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]
  have e3 := congrArg (coeff α) e2
  rw [coeff_C_mul, coeff_map, coeff_map, ← hu] at e3
  have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  have hx : x = ((a.coeff α : R) : K) * (((u⁻¹ : Rˣ) : R) : K) := by
    have e4 : x * ((u : R) : K) = ((a.coeff α : R) : K) := e3
    rw [← e4, mul_assoc, h1, mul_one]
  rw [hx]
  exact R.mul_mem (a.coeff α).2 (u⁻¹ : Rˣ).1.2

theorem isUnitIn_of_isUnitIn_gaussPoint {x : K} (h : IsUnitIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) x)) : IsUnitIn R x :=
  ⟨mem_of_algebraMap_mem_gaussPoint R h.1, fun h0 => h.2.1 (by rw [h0, map_zero]),
    mem_of_algebraMap_mem_gaussPoint R (by rw [map_inv₀]; exact h.2.2)⟩

theorem algebraMap_mem_spanIn_gaussPoint {X : Set K} {x : K} (hx : x ∈ spanIn R X) :
    algebraMap K (RationalFunctionField K j) x ∈ spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' X) := by
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have hr : algebraMap K (RationalFunctionField K j) (r • a) =
        (⟨algebraMap K (RationalFunctionField K j) r, algebraMap_mem_gaussPoint R r.2⟩ : gaussPoint (j := j) R) • algebraMap K (RationalFunctionField K j) a := by
      show algebraMap K (RationalFunctionField K j) ((r : K) * a) = algebraMap K (RationalFunctionField K j) (r : K) * algebraMap K (RationalFunctionField K j) a
      rw [map_mul]
    rw [hr]
    exact Submodule.smul_mem _ _ ha

theorem mem_spanIn_of_algebraMap_mem_spanIn_gaussPoint {X : Set K} (hX : X ⊆ R) {x : K} (hx : x ∈ R)
    (h : algebraMap K (RationalFunctionField K j) x ∈ spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' X)) : x ∈ spanIn R X := by
  let I : Ideal R := Submodule.comap (Algebra.linearMap R K) (Submodule.span R X)
  have hsub : algebraMap K (RationalFunctionField K j) '' X ⊆ algebraMap K (RationalFunctionField K j) '' ((↑) '' (I : Set R)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨⟨t, hX ht⟩, Submodule.subset_span ht, rfl⟩, rfl⟩
  have h2 : algebraMap K (RationalFunctionField K j) ((⟨x, hx⟩ : R) : K) ∈
      spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (I : Set R))) :=
    Submodule.span_mono hsub h
  exact mem_ideal_of_algebraMap_mem_spanIn_gaussPoint R I ⟨x, hx⟩ h2

theorem mem_radicalIn_of_algebraMap_mem_radicalIn_gaussPoint {X : Set K} (hX : X ⊆ R) {x : K} (hx : x ∈ R)
    (h : algebraMap K (RationalFunctionField K j) x ∈ radicalIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' X)) : x ∈ radicalIn R X := by
  obtain ⟨-, n, hn⟩ := h
  rw [← map_pow] at hn
  exact ⟨hx, n, mem_spanIn_of_algebraMap_mem_spanIn_gaussPoint R hX (R.pow_mem hx n) hn⟩

theorem algebraMap_mem_radicalIn_gaussPoint {X : Set K} {x : K} (hx : x ∈ radicalIn R X) :
    algebraMap K (RationalFunctionField K j) x ∈ radicalIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' X) := by
  obtain ⟨hxR, n, hn⟩ := hx
  exact ⟨algebraMap_mem_gaussPoint R hxR, n, by rw [← map_pow]; exact algebraMap_mem_spanIn_gaussPoint R hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent

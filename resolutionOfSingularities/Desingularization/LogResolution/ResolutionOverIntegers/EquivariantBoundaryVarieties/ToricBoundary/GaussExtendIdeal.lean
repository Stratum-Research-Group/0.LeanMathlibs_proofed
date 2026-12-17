import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionDescentProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction MvPolynomial IsLocalRing
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mem_spanIn_singleton_iff {R : Subalgebra k L} {m z : L} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : L) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radicalIn_singleton {R : Subalgebra k L} {m x y : L} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : L) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn_singleton {R : Subalgebra k L} {m x : L} (r : R) (hx : x ∈ radicalIn R {m}) : (r : L) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 ha
  refine mem_spanIn_singleton_iff.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k L} {m : L} (hm : m ∈ R) {S : Set L} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn_singleton hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn_singleton r ha

end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

theorem exists_isUnit_coeff_of_reduction_ne_zero {b : MvPolynomial (Fin j) R} (hb : reduction R b ≠ 0) : ∃ α, IsUnit (b.coeff α) := by
  by_contra h
  push_neg at h
  apply hb
  ext α
  rw [reduction, coeff_map, MvPolynomial.coeff_zero_apply]
  exact (residue_eq_zero_iff _).2 (h α)

theorem algebraMap_mem_gaussPoint {x : K} (hx : x ∈ R) : algebraMap K (RationalFunctionField K j) x ∈ gaussPoint (j := j) R := by
  rw [algebraMap_eq_evalPolynomial_div hx]; exact div_mem_gaussPoint R (reduction_one_ne_zero R)

noncomputable def gaussExtendIdeal (I : Ideal R) : Submodule (gaussPoint (j := j) R) (RationalFunctionField K j) where
  carrier := {z | ∃ a b : MvPolynomial (Fin j) R, reduction R b ≠ 0 ∧ a ∈ Ideal.map C I ∧ z = evalPolynomial R a / evalPolynomial R b}
  add_mem' := by
    rintro _ _ ⟨a, b, hb, ha, rfl⟩ ⟨c, d, hd, hc, rfl⟩
    exact ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd,
      add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hc), by
      rw [div_add_div _ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb) (evalPolynomial_ne_zero_of_reduction_ne_zero R hd), map_add, map_mul, map_mul, map_mul]⟩
  zero_mem' := ⟨0, 1, reduction_one_ne_zero R, zero_mem _, by rw [map_zero, zero_div]⟩
  smul_mem' := by
    rintro ⟨_, c, d, hd, rfl⟩ _ ⟨a, b, hb, ha, rfl⟩
    refine ⟨c * a, d * b, by rw [map_mul]; exact mul_ne_zero hd hb, Ideal.mul_mem_left _ _ ha, ?_⟩
    show evalPolynomial R c / evalPolynomial R d * (evalPolynomial R a / evalPolynomial R b) = _
    rw [map_mul, map_mul, div_mul_div_comm]

theorem mem_ideal_of_algebraMap_mem_spanIn_gaussPoint (I : Ideal R) (x : R)
    (h : algebraMap K (RationalFunctionField K j) (x : K) ∈
      spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (I : Set R)))) : x ∈ I := by
  have hle : Submodule.span (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (I : Set R))) ≤ gaussExtendIdeal R I := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨C i, 1, reduction_one_ne_zero R, Ideal.mem_map_of_mem _ hi, by rw [map_one, div_one, evalPolynomial_C]⟩
  obtain ⟨a, b, hb, ha, e⟩ := hle h
  obtain ⟨α, u, hu⟩ := exists_isUnit_coeff_of_reduction_ne_zero R hb
  have e2 : C x * b = a := by
    apply evalPolynomial_injective R
    rw [map_mul, evalPolynomial_C, e, div_mul_cancel₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]
  have h3 := (mem_map_C_iff.1 ha) α
  rw [← e2, coeff_C_mul, ← hu] at h3
  have : x = x * (u : R) * ((u⁻¹ : Rˣ) : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [this]; exact Ideal.mul_mem_right _ _ h3

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent

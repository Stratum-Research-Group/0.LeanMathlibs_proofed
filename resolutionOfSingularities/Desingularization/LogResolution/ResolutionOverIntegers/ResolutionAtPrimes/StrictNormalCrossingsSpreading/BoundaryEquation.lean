import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.NonUnitsIn
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

def IsPrimeSpanIn (R : Subalgebra k K) (x : K) : Prop :=
  ∀ a b : K, a ∈ R → b ∈ R → a * b ∈ spanIn R {x} → a ∈ spanIn R {x} ∨ b ∈ spanIn R {x}

theorem one_notMem_spanIn_singleton {x : K} (hx : x ∈ nonUnitsIn R) : (1 : K) ∉ spanIn R {x} := by
  intro h
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton.1 h
  have hx0 : x ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact one_ne_zero e
  have er : r = x⁻¹ := eq_inv_of_mul_eq_one_left e.symm
  exact hx.2 ⟨hx.1, hx0, er ▸ hr⟩

theorem mem_spanIn_of_pow_mem_of_isPrimeSpanIn {x : K} (hpr : IsPrimeSpanIn R x) (hx : x ∈ nonUnitsIn R) {a : K} (ha : a ∈ R) :
    ∀ n : ℕ, a ^ n ∈ spanIn R {x} → a ∈ spanIn R {x}
  | 0, h => absurd (by simpa using h) (one_notMem_spanIn_singleton hx)
  | n + 1, h => by
    rw [pow_succ] at h
    rcases hpr _ _ (R.pow_mem ha n) ha h with h1 | h1
    · exact mem_spanIn_of_pow_mem_of_isPrimeSpanIn hpr hx ha n h1
    · exact h1

theorem prod_notMem_spanIn_of_isPrimeSpanIn {x : K} (hpr : IsPrimeSpanIn R x) (hx : x ∈ nonUnitsIn R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ R) (hn : ∀ i ∈ s, f i ∉ spanIn R {x}) : ∏ i ∈ s, f i ∉ spanIn R {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_notMem_spanIn_singleton hx
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    rcases hpr _ _ (hf a (Finset.mem_insert_self a s)) (Subalgebra.prod_mem _ fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)) h with h1 | h1
    · exact hn a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hn i (Finset.mem_insert_of_mem hi)) h1

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {R : Subalgebra k K} {πR : Set K}

theorem spanIn_boundaryEquation_eq (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) :
    spanIn R {C.boundaryEquation i} = spanIn R (Subtype.val '' ({MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i)} : Set R)) := by
  rw [Set.image_singleton]; rfl

theorem isPrimeSpanIn_boundaryEquation (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) : IsPrimeSpanIn R (C.boundaryEquation i) := by
  intro a b ha hb h
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have hp := MonomialDegreeIdeal.isPrime_span_image_comp_inl (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS)
    (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim {i}
  rw [Set.image_singleton] at hp
  rw [spanIn_boundaryEquation_eq C hS i] at h ⊢
  have h' := (MonomialDegreeIdeal.coe_mem_spanIn_iff _ (⟨a, ha⟩ * ⟨b, hb⟩ : R)).1 h
  rcases hp.mem_or_mem h' with h1 | h1
  · exact Or.inl ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨a, ha⟩).2 h1)
  · exact Or.inr ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨b, hb⟩).2 h1)

theorem boundaryEquation_notMem_spanIn (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) {i l : Fin C.r} (hil : l ≠ i) :
    C.boundaryEquation l ∉ spanIn R {C.boundaryEquation i} := by
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have h := MonomialDegreeIdeal.notMem_span_image_comp_inl (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS)
    (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim (S := {i}) (i := l) (by simpa using hil)
  rw [Set.image_singleton] at h
  rw [spanIn_boundaryEquation_eq C hS i]
  intro hm
  exact h ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl l))).1 hm)

theorem boundaryEquation_mem_nonUnitsIn (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) : C.boundaryEquation i ∈ nonUnitsIn R := by
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  have h := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS (Sum.inl i)
  refine ⟨MonomialDegreeIdeal.boundaryEquation_mem C hS i, fun hu => ?_⟩
  have h2 := (NormalAffineChart.isUnitIn_iff_isUnit (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i))).1 hu
  exact (IsLocalRing.mem_maximalIdeal _).1 h h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality

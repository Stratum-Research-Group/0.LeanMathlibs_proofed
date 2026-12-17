import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SncCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorGenericPoint
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isPrime_span_parameters_and_ne_zero [IsNoetherianRing k] [FaithfulSMul k K] {R : Subalgebra k K} (hR : IsChartPoint R) {πR : Set K}
    (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (j : Fin C.c) :
    (Ideal.span {(⟨C.y j, C.yR j⟩ : R)}).IsPrime ∧ C.y j ≠ 0 := by
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hR
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hR
  have hspan := MonomialDegreeIdeal.span_maximalIdealGenerators C hS
  have hf := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS
  have hdim : ringKrullDim R = ((Fintype.card (Fin C.r ⊕ Fin C.c) : ℕ) : WithBot ℕ∞) := by
    rw [C.dim]; simp
  have hli := MonomialDegreeIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal _ hf hspan hdim
  have hreg := MonomialDegreeIdeal.isRegularLocalRing_of_span_eq_maximalIdeal _ hspan hdim
  have hp := MonomialDegreeIdeal.isPrime_span_image_of_isRegularLocalRing _ hf hli hreg {Sum.inr j}
  rw [Set.image_singleton] at hp
  refine ⟨hp, fun h0 => ?_⟩
  apply hli.ne_zero (Sum.inr j)
  have e : (⟨MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inr j), hf (Sum.inr j)⟩ : maximalIdeal R) = 0 :=
    Subtype.ext (Subtype.ext h0)
  simp only [e, map_zero]

theorem mem_span_singleton_iff {R : Subalgebra k K} {f : K} (hf : f ∈ R) {z : R} :
    z ∈ Ideal.span {(⟨f, hf⟩ : R)} ↔ ∃ c ∈ R, (z : K) = c * f := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, c.2, by rw [← hc]; rfl⟩
  · rintro ⟨c, hc, e⟩; exact ⟨⟨c, hc⟩, Subtype.ext (by rw [e]; rfl)⟩

theorem isPrime_span_of_isLocalizationOf {A R : Subalgebra k K} (hAR : IsLocalizationOf A R) {f : K} (hfA : f ∈ A)
    (hP : (Ideal.span {(⟨f, hfA⟩ : A)}).IsPrime) (hfR : f ∈ nonUnitsIn R) :
    (Ideal.span {(⟨f, hfR.1⟩ : R)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : R) ∈ Ideal.span {(⟨f, hfR.1⟩ : R)} := by rw [htop]; trivial
    obtain ⟨c, hc, e⟩ := (mem_span_singleton_iff hfR.1).1 h1
    have hf0 : f ≠ 0 := by rintro rfl; simp at e
    apply hfR.2
    refine ⟨hfR.1, hf0, ?_⟩
    have : f⁻¹ = c := by
      have e' : (1 : K) = c * f := e
      field_simp; linear_combination e'
    rw [this]; exact hc
  · obtain ⟨c, hc, e⟩ := (mem_span_singleton_iff hfR.1).1 hab
    obtain ⟨a1, ha1, s1, hs1, hs1u, ea⟩ := hAR.2 a a.2
    obtain ⟨b1, hb1, s2, hs2, hs2u, eb⟩ := hAR.2 b b.2
    obtain ⟨c1, hc1, s3, hs3, hs3u, ec⟩ := hAR.2 c hc
    have hs10 := hs1u.2.1
    have hs20 := hs2u.2.1
    have hs30 := hs3u.2.1
    have key : a1 * b1 * s3 = (c1 * s1 * s2) * f := by
      have e2 : (a : K) * b = c * f := by rw [← e]; rfl
      rw [ea, eb, ec] at e2
      field_simp at e2
      linear_combination e2
    have hmem : (⟨a1 * b1 * s3, by
        exact mul_mem (mul_mem ha1 hb1) hs3⟩ : A) ∈ Ideal.span {(⟨f, hfA⟩ : A)} :=
      (mem_span_singleton_iff hfA).2 ⟨_, mul_mem (mul_mem hc1 hs1) hs2, key⟩
    have hmem' : (⟨a1, ha1⟩ : A) * ⟨b1, hb1⟩ * ⟨s3, hs3⟩ ∈ Ideal.span {(⟨f, hfA⟩ : A)} := hmem
    rcases hP.mem_or_mem hmem' with h12 | h3
    · rcases hP.mem_or_mem h12 with h1 | h2
      · left
        obtain ⟨t, ht, et⟩ := (mem_span_singleton_iff hfA).1 h1
        refine (mem_span_singleton_iff hfR.1).2 ⟨t * s1⁻¹, mul_mem (hAR.1 ht) hs1u.2.2, ?_⟩
        rw [ea]; simp only at et; rw [et]; field_simp
      · right
        obtain ⟨t, ht, et⟩ := (mem_span_singleton_iff hfA).1 h2
        refine (mem_span_singleton_iff hfR.1).2 ⟨t * s2⁻¹, mul_mem (hAR.1 ht) hs2u.2.2, ?_⟩
        rw [eb]; simp only at et; rw [et]; field_simp
    · exfalso
      obtain ⟨t, ht, et⟩ := (mem_span_singleton_iff hfA).1 h3
      simp only at et
      apply hfR.2
      have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at et; exact hs30 et
      refine ⟨hfR.1, hf0, ?_⟩
      have : f⁻¹ = t * s3⁻¹ := by
        have h1 : t * s3⁻¹ * f = 1 := by rw [mul_right_comm, ← et, mul_inv_cancel₀ hs30]
        exact (eq_inv_of_mul_eq_one_left h1).symm
      rw [this]; exact mul_mem (hAR.1 ht) hs3u.2.2

theorem ne_zero_and_isPrime_span_of_eq_mul [FaithfulSMul k K] {R : Subalgebra k K} {f f' b : K} (hf : f ∈ nonUnitsIn R) (hf' : f' ∈ R) (hb : b ∈ R)
    (e : f' = b * f) (hf'0 : f' ≠ 0) (hP : (Ideal.span {(⟨f', hf'⟩ : R)}).IsPrime) :
    f ≠ 0 ∧ (Ideal.span {(⟨f, hf.1⟩ : R)}).IsPrime := by
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hf'0 e
  have hb0 : b ≠ 0 := by rintro rfl; rw [zero_mul] at e; exact hf'0 e
  refine ⟨hf0, ?_⟩
  have hbf : (⟨b, hb⟩ : R) * ⟨f, hf.1⟩ ∈ Ideal.span {(⟨f', hf'⟩ : R)} :=
    (mem_span_singleton_iff hf').2 ⟨1, one_mem _, by simp [e]⟩
  have hbu : IsUnitIn R b := by
    rcases hP.mem_or_mem hbf with h1 | h2
    · obtain ⟨c, hc, ec⟩ := (mem_span_singleton_iff hf').1 h1
      simp only at ec
      exfalso; apply hf.2
      refine ⟨hf.1, hf0, ?_⟩
      have : f⁻¹ = c := by
        rw [e] at ec
        have h' : b * (1 - c * f) = 0 := by linear_combination ec
        rcases mul_eq_zero.1 h' with h | h
        · exact absurd h hb0
        · exact (eq_inv_of_mul_eq_one_left (by linear_combination -h : c * f = 1)).symm
      rw [this]; exact hc
    · obtain ⟨c, hc, ec⟩ := (mem_span_singleton_iff hf').1 h2
      simp only at ec
      refine ⟨hb, hb0, ?_⟩
      have : b⁻¹ = c := by
        rw [e] at ec
        have h' : f * (1 - c * b) = 0 := by linear_combination ec
        rcases mul_eq_zero.1 h' with h | h
        · exact absurd h hf0
        · exact (eq_inv_of_mul_eq_one_left (by linear_combination -h : c * b = 1)).symm
      rw [this]; exact hc
  have heq : Ideal.span {(⟨f', hf'⟩ : R)} = Ideal.span {(⟨f, hf.1⟩ : R)} := by
    have : (⟨f', hf'⟩ : R) = ⟨f, hf.1⟩ * ⟨b, hb⟩ := Subtype.ext (by simp [e, mul_comm])
    rw [this]
    exact Ideal.span_singleton_mul_right_unit ((NormalAffineChart.isUnitIn_iff_isUnit ⟨b, hb⟩).1 hbu) _
  rwa [← heq]

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals

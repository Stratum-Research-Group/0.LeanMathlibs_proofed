import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace PrimeMultiplicity

variable {C : Type*} [CommRing C] [IsDomain C]

theorem finiteMultiplicity_of_prime {y z : C} (hy : Prime y) (hz : Prime z) : FiniteMultiplicity y z := by
  refine ⟨1, ?_⟩
  rintro ⟨c, hc⟩
  have e : y ^ (1 + 1) * c = y * (y * c) := by ring
  rw [e] at hc
  rcases hz.irreducible.isUnit_or_isUnit hc with h | h
  · exact hy.not_isUnit h
  · exact hy.not_isUnit (isUnit_of_mul_isUnit_left h)

theorem prod_pow_dvd_of_emultiplicity_le {ι : Type*} (x : ι → C) (α : ι → ℕ) (hx : ∀ i, Prime (x i) ∨ IsUnit (x i))
    (s : Finset ι) : ∀ d : C, (∀ i ∈ s, Prime (x i) → 0 < α i →
      emultiplicity (x i) (∏ j ∈ s, x j ^ α j) ≤ emultiplicity (x i) d) →
      (∏ j ∈ s, x j ^ α j) ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d _; simp
  | insert j s hj ih =>
    intro d hd
    rw [Finset.prod_insert hj] at hd ⊢
    by_cases hp : Prime (x j) ∧ 0 < α j
    · obtain ⟨hpj, hαj⟩ := hp
      have h1 : (α j : ℕ∞) ≤ emultiplicity (x j) d :=
        le_trans (le_emultiplicity_of_pow_dvd (dvd_mul_right _ _)) (hd j (Finset.mem_insert_self _ _) hpj hαj)
      obtain ⟨d', rfl⟩ := pow_dvd_of_le_emultiplicity h1
      refine mul_dvd_mul_left _ (ih d' fun i hi hpi hαi => ?_)
      have h2 := hd i (Finset.mem_insert_of_mem hi) hpi hαi
      rw [emultiplicity_mul hpi, emultiplicity_mul hpi] at h2
      have hne : emultiplicity (x i) (x j ^ α j) ≠ ⊤ := by
        rw [emultiplicity_pow hpi]
        exact WithTop.mul_ne_top (ENat.natCast_ne_top _)
          (finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_of_prime hpi hpj))
      exact (WithTop.add_le_add_iff_left hne).1 h2
    · have hu : IsUnit (x j ^ α j) := by
        rcases hx j with h | h
        · have h0 : α j = 0 := by
            by_contra h0; exact hp ⟨h, Nat.pos_of_ne_zero h0⟩
          simp [h0]
        · exact h.pow _
      rw [hu.mul_left_dvd]
      refine ih d fun i hi hpi hαi => ?_
      have h2 := hd i (Finset.mem_insert_of_mem hi) hpi hαi
      have h0 : emultiplicity (x i) (x j ^ α j) = 0 :=
        emultiplicity_eq_zero.mpr fun h => hpi.not_isUnit (isUnit_of_dvd_unit h hu)
      rwa [emultiplicity_mul hpi, h0, zero_add] at h2

theorem emultiplicity_le_of_mem_span_localization {y f d : C} (hy : Prime y) [(Ideal.span {y}).IsPrime]
    (h : algebraMap C (Localization.AtPrime (Ideal.span {y})) d ∈
      Ideal.span {algebraMap C (Localization.AtPrime (Ideal.span {y})) f}) :
    emultiplicity y f ≤ emultiplicity y d := by
  set L := Localization.AtPrime (Ideal.span {y})
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {y}).primeCompl z
  have spec := IsLocalization.mk'_spec L c s
  have e : algebraMap C L (c * f) = algebraMap C L (s * d) := by
    rw [map_mul, map_mul]
    linear_combination (-(algebraMap C L f)) * spec + (algebraMap C L (s : C)) * hz
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (Ideal.span {y}).primeCompl L).mp e
  have h0 : ∀ u : (Ideal.span {y}).primeCompl, emultiplicity y (u : C) = 0 := fun u =>
    emultiplicity_eq_zero.mpr fun hd => u.2 (Ideal.mem_span_singleton.mpr hd)
  have := congrArg (emultiplicity y) ht
  simp only [emultiplicity_mul hy, h0, zero_add] at this
  rw [← this]
  exact le_add_self

theorem isDiscreteValuationRing_localization_span_prime [IsNoetherianRing C] {y : C} (hy : Prime y) [(Ideal.span {y}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {y})) := by
  set L := Localization.AtPrime (Ideal.span {y})
  have hP : (IsLocalRing.maximalIdeal L).IsPrincipal := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hPIR : IsPrincipalIdealRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 1 5).mpr hP
  have hinj : Function.Injective (algebraMap C L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {y}))
  refine { hPIR with not_a_field' := ?_ }
  intro hbot
  have hm : algebraMap C L y ∈ IsLocalRing.maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  rw [hbot, Ideal.mem_bot, ← map_zero (algebraMap C L)] at hm
  exact hy.ne_zero (hinj hm)

end PrimeMultiplicity

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses IsLocalRing
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isChartPoint_localizationAt {R : Subalgebra k K} (hR : IsChartPoint R) (P : Ideal R) [hP : P.IsPrime] : IsChartPoint (localizationAt R P) := by
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hA, LocalSubalgebra.mem_spec_trans hRA ⟨P, hP, rfl⟩⟩

def toLocalizationAt (R : Subalgebra k K) (P : Ideal R) (a : R) : localizationAt R P := ⟨(a : K), le_localizationAt R P a.2⟩

theorem not_isUnit_toLocalizationAt_of_mem {R : Subalgebra k K} {P : Ideal R} (hP : P.IsPrime) {a : R} (ha : a ∈ P) :
    ¬ IsUnit (toLocalizationAt R P a) := fun hu => (LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hP a).1 ha ((LocalSubalgebra.isUnitIn_coe_iff (toLocalizationAt R P a)).2 hu)

theorem isDiscreteValuationRing_localizationAt_of_height_le_one [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) (P : Ideal R) [hP : P.IsPrime] (hh : P.height ≤ 1)
    (h0 : P ≠ ⊥) : IsDiscreteValuationRing (localizationAt R P) := by
  obtain ⟨hL, -, -, hN, -, hIC, -⟩ := LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint (isChartPoint_localizationAt hR P)
  have : IsLocalRing (localizationAt R P) := LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 hL
  letI : Algebra R (localizationAt R P) := (Subalgebra.inclusion (le_localizationAt R P)).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt R P) P := LocalSubalgebra.isLocalization_atPrime_localizationAt hP (le_localizationAt R P)
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt R P)
  have : Ring.KrullDimLE 1 (localizationAt R P) := by
    rw [Ring.krullDimLE_iff, hdim]; exact_mod_cast hh
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hm0 : maximalIdeal (localizationAt R P) ≠ ⊥ := by
    intro e
    have hm : toLocalizationAt R P a ∈ maximalIdeal (localizationAt R P) := (mem_maximalIdeal _).2 (not_isUnit_toLocalizationAt_of_mem hP ha)
    rw [e, Ideal.mem_bot] at hm
    exact ha0 (Subtype.ext (congrArg Subtype.val hm :))
  have hnf : ¬ IsField (localizationAt R P) := fun h => hm0 (isField_iff_maximalIdeal_eq.1 h)
  have key : IsIntegrallyClosed (localizationAt R P) ∧ ∃! Q : Ideal (localizationAt R P), Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨hIC, maximalIdeal _, ⟨hm0, inferInstance⟩, fun Q hQ => ?_⟩
    exact eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance Q hQ.1 hQ.2)
  exact ((IsDiscreteValuationRing.TFAE (localizationAt R P) hnf).out 1 4).2 key

theorem exists_dvd_pow_of_not_isUnit {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {x y : D} (hx0 : x ≠ 0)
    (hy : ¬ IsUnit y) : ∃ n : ℕ, x ∣ y ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  by_cases hy0 : y = 0
  · exact ⟨1, by rw [hy0, pow_one]; exact dvd_zero _⟩
  obtain ⟨j, u', rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hϖ
  have hj : j ≠ 0 := by
    rintro rfl; exact hy (by rw [pow_zero, mul_one]; exact u'.isUnit)
  refine ⟨m, Units.mul_left_dvd.2 ?_⟩
  rw [mul_pow, ← pow_mul]
  exact Dvd.dvd.mul_left (pow_dvd_pow ϖ (by nlinarith [Nat.pos_of_ne_zero hj])) _

theorem localizationAt_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] : localizationAt R (maximalIdeal R) = R := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => hx) ?_)) (le_localizationAt R _)
  rintro x ⟨b, hb, rfl⟩
  have hu : IsUnit b := by
    by_contra h; exact hb ((mem_maximalIdeal _).2 h)
  exact ((LocalSubalgebra.isUnitIn_coe_iff b).2 hu).2.2

theorem localizationAt_antitone {R : Subalgebra k K} {P Q : Ideal R} (hQ : Q.IsPrime) (h : Q ≤ P) : localizationAt R P ≤ localizationAt R Q := by
  refine Algebra.adjoin_le (Set.union_subset (le_localizationAt R Q) ?_)
  rintro x ⟨b, hb, rfl⟩
  exact (isUnitIn_localizationAt (fun h' => hb (h h'))).2.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion

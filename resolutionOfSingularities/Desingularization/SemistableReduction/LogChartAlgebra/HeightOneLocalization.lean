import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
namespace Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses IsLocalRing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_localization {R : Subalgebra k K} (hR : IsPoint R) (P : Ideal R) [hP : P.IsPrime] : IsPoint (Desingularization.LogRegularModels.localizationAt R P) := by
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hA, Localizations.mem_spec_trans hRA ⟨P, hP, rfl⟩⟩

def toLocalization (R : Subalgebra k K) (P : Ideal R) (a : R) : Desingularization.LogRegularModels.localizationAt R P := ⟨(a : K), le_localizationAt R P a.2⟩

theorem toLocalization_not_isUnit_of_mem {R : Subalgebra k K} {P : Ideal R} (hP : P.IsPrime) {a : R} (ha : a ∈ P) :
    ¬ IsUnit (toLocalization R P a) := fun hu => (Localizations.mem_iff_not_isUnitIn_localizationAt hP a).1 ha ((Localizations.isUnitIn_coe_iff_isUnit (toLocalization R P a)).2 hu)

theorem isDiscreteValuationRing_localization_of_height_le_one {R : Subalgebra k K} (hR : IsPoint R) (P : Ideal R) [hP : P.IsPrime] (hh : P.height ≤ 1)
    (h0 : P ≠ ⊥) : IsDiscreteValuationRing (Desingularization.LogRegularModels.localizationAt R P) := by
  obtain ⟨hL, -, -, hN, -, hIC, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint (isPoint_localization hR P)
  have : IsLocalRing (Desingularization.LogRegularModels.localizationAt R P) := Localizations.isLocalSubalgebra_iff_isLocalRing.1 hL
  letI : Algebra R (Desingularization.LogRegularModels.localizationAt R P) := (Subalgebra.inclusion (le_localizationAt R P)).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (Desingularization.LogRegularModels.localizationAt R P) P := Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt R P)
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height P (Desingularization.LogRegularModels.localizationAt R P)
  have : Ring.KrullDimLE 1 (Desingularization.LogRegularModels.localizationAt R P) := by
    rw [Ring.krullDimLE_iff, hdim]; exact_mod_cast hh
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hm0 : maximalIdeal (Desingularization.LogRegularModels.localizationAt R P) ≠ ⊥ := by
    intro e
    have hm : toLocalization R P a ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt R P) := (mem_maximalIdeal _).2 (toLocalization_not_isUnit_of_mem hP ha)
    rw [e, Ideal.mem_bot] at hm
    exact ha0 (Subtype.ext (congrArg Subtype.val hm :))
  have hnf : ¬ IsField (Desingularization.LogRegularModels.localizationAt R P) := fun h => hm0 (isField_iff_maximalIdeal_eq.1 h)
  have key : IsIntegrallyClosed (Desingularization.LogRegularModels.localizationAt R P) ∧ ∃! Q : Ideal (Desingularization.LogRegularModels.localizationAt R P), Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨hIC, maximalIdeal _, ⟨hm0, inferInstance⟩, fun Q hQ => ?_⟩
    exact eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance Q hQ.1 hQ.2)
  exact ((IsDiscreteValuationRing.TFAE (Desingularization.LogRegularModels.localizationAt R P) hnf).out 1 4).2 key

theorem exists_dvd_pow_of_ne_zero_of_not_isUnit {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] {x y : D} (hx0 : x ≠ 0)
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

theorem localization_maximalIdeal_eq_self {R : Subalgebra k K} [IsLocalRing R] : Desingularization.LogRegularModels.localizationAt R (maximalIdeal R) = R := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => hx) ?_)) (le_localizationAt R _)
  rintro x ⟨b, hb, rfl⟩
  have hu : IsUnit b := by
    by_contra h; exact hb ((mem_maximalIdeal _).2 h)
  exact ((Localizations.isUnitIn_coe_iff_isUnit b).2 hu).2.2

theorem localization_le_localization_of_le {R : Subalgebra k K} {P Q : Ideal R} (hQ : Q.IsPrime) (h : Q ≤ P) : Desingularization.LogRegularModels.localizationAt R P ≤ Desingularization.LogRegularModels.localizationAt R Q := by
  refine Algebra.adjoin_le (Set.union_subset (le_localizationAt R Q) ?_)
  rintro x ⟨b, hb, rfl⟩
  exact (isUnitIn_localizationAt (fun h' => hb (h h'))).2.2

end Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion

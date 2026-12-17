import Mathlib
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.FunctorialResolution.LaurentPolynomialSmoothness.SmoothMultiLaurent
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.LaurentDescent

open AddMonoidAlgebra IsLocalRing

theorem mem_map_algebraMap_iff_coeff {C : Type u} [CommRing C] {M : Type*} [AddCommMonoid M] (I : Ideal C)
    (x : AddMonoidAlgebra C M) : x ∈ I.map (algebraMap C (AddMonoidAlgebra C M)) ↔ ∀ m, x.coeff m ∈ I := by
  constructor
  · intro hx m
    have hle : I.map (algebraMap C (AddMonoidAlgebra C M)) ≤
        RingHom.ker (mapRingHom M (Ideal.Quotient.mk I)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, mapRingHom_comp_algebraMap,
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
    have h := congrArg (fun y => y.coeff m) (RingHom.mem_ker.mp (hle hx))
    simp only [coeff_mapRingHom, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · intro hx
    rw [← sum_coeff_single x, Finsupp.sum]
    refine Ideal.sum_mem _ fun m _ => ?_
    have hs : single m (x.coeff m) = algebraMap C (AddMonoidAlgebra C M) (x.coeff m) * single m 1 := by
      simp [coe_algebraMap, single_mul_single]
    rw [hs]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hx m))

variable {C : Type u} [CommRing C]

noncomputable abbrev extendedPrime (Q : Ideal C) (n : ℕ) : Ideal (AddMonoidAlgebra C (Fin n →₀ ℤ)) :=
  Q.map (algebraMap C (AddMonoidAlgebra C (Fin n →₀ ℤ)))

theorem extendedPrime_eq_ker (Q : Ideal C) (n : ℕ) :
    extendedPrime Q n = RingHom.ker (mapRingHom (Fin n →₀ ℤ) (Ideal.Quotient.mk Q)) := by
  ext x
  show x ∈ Q.map (algebraMap C _) ↔ _
  rw [mem_map_algebraMap_iff_coeff, RingHom.mem_ker, AddMonoidAlgebra.ext_iff, coeff_zero,
    Finsupp.ext_iff]
  simp only [coeff_mapRingHom, Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

instance extendedPrime_isPrime (Q : Ideal C) [Q.IsPrime] (n : ℕ) : (extendedPrime Q n).IsPrime := by
  have := Desingularization.FunctorialResolution.LaurentPolynomialSmoothness.isDomain_multiLaurent (C ⧸ Q) n
  rw [extendedPrime_eq_ker]
  exact RingHom.ker_isPrime _

instance extendedPrime_liesOver (Q : Ideal C) (n : ℕ) : (extendedPrime Q n).LiesOver Q := by
  refine ⟨?_⟩
  ext c
  rw [Ideal.under, Ideal.mem_comap, mem_map_algebraMap_iff_coeff]
  simp only [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  constructor
  · intro h; exact fun m => by
      by_cases hm : m = 0
      · subst hm; simpa [coeff_single] using h
      · simp [coeff_single, Ne.symm hm, Q.zero_mem]
  · intro h; simpa [coeff_single] using h 0

theorem isNoetherianRing_of_faithfullyFlat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [IsNoetherianRing B] : IsNoetherianRing A := by
  refine isNoetherian_def.mpr fun I => ?_
  exact Ideal.FG.of_FG_map_of_faithfullyFlat (S := B) (IsNoetherian.noetherian _)

theorem isRegularLocalRing_of_extendedPrime (Q : Ideal C) [Q.IsPrime] (n : ℕ)
    [h : IsRegularLocalRing (Localization.AtPrime (extendedPrime Q n))] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  letI := Localization.AtPrime.algebraOfLiesOver Q (extendedPrime Q n)
  have hflat : Module.Flat (Localization.AtPrime Q) (Localization.AtPrime (extendedPrime Q n)) :=
    inferInstance
  have hloc : IsLocalHom
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime (extendedPrime Q n))) :=
    inferInstance
  have hff : Module.FaithfullyFlat (Localization.AtPrime Q)
      (Localization.AtPrime (extendedPrime Q n)) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI := isNoetherianRing_of_faithfullyFlat (Localization.AtPrime Q)
    (Localization.AtPrime (extendedPrime Q n))
  have hmax : (maximalIdeal (Localization.AtPrime Q)).map
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime (extendedPrime Q n))) =
      maximalIdeal (Localization.AtPrime (extendedPrime Q n)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q),
      ← Localization.AtPrime.map_eq_maximalIdeal (I := extendedPrime Q n), Ideal.map_map,
      ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq C (AddMonoidAlgebra C (Fin n →₀ ℤ))
        (Localization.AtPrime (extendedPrime Q n)), ← Ideal.map_map]
  refine (Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber
    _ _ ?_).mpr h
  rw [hmax]
  letI := Ideal.Quotient.field (maximalIdeal (Localization.AtPrime (extendedPrime Q n)))
  infer_instance

end Desingularization.FunctorialResolution.LaurentDescent

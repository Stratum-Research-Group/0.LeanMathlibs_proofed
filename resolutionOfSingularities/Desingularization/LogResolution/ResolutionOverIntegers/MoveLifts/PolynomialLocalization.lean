import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.RegularLocalizationComap
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalizationProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
open IsLocalRing

namespace FaithfullyFlatPolynomialLocalization

theorem faithfullyFlat_polynomialLocalization (R : Type u) [CommRing R] [IsLocalRing R] (N : ℕ)
    (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime]
    (hP : P.comap MvPolynomial.C = maximalIdeal R) : Module.FaithfullyFlat R (PolynomialLocalization R N P) :=
  faithfullyFlat_localization_of_comap_eq_maximalIdeal R P (by rw [MvPolynomial.algebraMap_eq]; exact hP)

noncomputable def localizationAtMaximalIdealEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    Localization.AtPrime (maximalIdeal R) ≃+* R :=
  (IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R))
    (fun x hx => IsUnit.mem_submonoid_iff x |>.mpr (notMem_maximalIdeal.mp hx))).toRingEquiv.symm

end FaithfullyFlatPolynomialLocalization

theorem polynomialLocalizationIsRegularIff : PolynomialLocalizationIsRegularIff.{u} := by
  intro R _ _ _ N P _ hP
  have hc : P.comap (algebraMap R (MvPolynomial (Fin N) R)) = maximalIdeal R := by
    rw [MvPolynomial.algebraMap_eq]; exact hP
  constructor
  · intro h
    refine Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_mvPolynomial_of_comap R (Fin N) P (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc.symm ?_)
    exact IsRegularLocalRing.of_ringEquiv (FaithfullyFlatPolynomialLocalization.localizationAtMaximalIdealEquiv R).symm
  · intro h
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc (FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_mvPolynomial R (Fin N) P h)
    exact IsRegularLocalRing.of_ringEquiv (FaithfullyFlatPolynomialLocalization.localizationAtMaximalIdealEquiv R)

theorem polynomialLocalizationPreservesPrimes : PolynomialLocalizationPreservesPrimes.{u} := by
  intro R _ _ _ N P _ hP
  have := FaithfullyFlatPolynomialLocalization.faithfullyFlat_polynomialLocalization R N P hP
  refine ⟨fun Q hQ => ?_, fun I => Ideal.comap_map_eq_self_of_faithfullyFlat I⟩
  have : Q.IsPrime := hQ
  have hker : RingHom.ker (MvPolynomial.map (σ := Fin N) (Ideal.Quotient.mk Q)) =
      Q.map MvPolynomial.C := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
  have hpr : (Q.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R)).IsPrime := by
    rw [← hker]; exact RingHom.ker_isPrime _
  have hle : Q.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) ≤ P := by
    rw [Ideal.map_le_iff_le_comap, hP]; exact le_maximalIdeal hQ.ne_top
  have hdisj : Disjoint (P.primeCompl : Set (MvPolynomial (Fin N) R))
      ((Q.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) : Ideal _) : Set _) :=
    Set.disjoint_left.mpr fun x hx hxQ => hx (hle hxQ)
  have h2 := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl (PolynomialLocalization R N P) _ hpr hdisj
  rwa [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin N) R) (PolynomialLocalization R N P), ← Ideal.map_map,
    MvPolynomial.algebraMap_eq]

theorem polynomialLocalizationIsPrincipalIff : PolynomialLocalizationIsPrincipalIff.{u} := by
  intro R _ _ _ N P _ hP I
  have := FaithfullyFlatPolynomialLocalization.faithfullyFlat_polynomialLocalization R N P hP
  constructor
  · intro h
    refine ⟨⟨algebraMap R (PolynomialLocalization R N P) (Submodule.IsPrincipal.generator I), ?_⟩⟩
    conv_lhs => rw [← Ideal.span_singleton_generator I]
    rw [Ideal.map_span, Set.image_singleton]
  · intro h
    obtain ⟨g, hg⟩ := h.principal
    have h1 : (I.map (algebraMap R (PolynomialLocalization R N P))).spanFinrank ≤ 1 := by
      rw [hg]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton g)).trans ?_
      rw [Set.ncard_singleton]
    have h2 := (FaithfullyFlatPolynomialLocalization.spanFinrank_le_spanFinrank_map (A := PolynomialLocalization R N P) I (Ideal.fg_of_isNoetherianRing I)).trans h1
    obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank
      (Ideal.fg_of_isNoetherianRing I)
    have : s.encard ≤ 1 := by rw [hs]; exact_mod_cast h2
    rcases Set.encard_le_one_iff_eq.mp this with rfl | ⟨x, rfl⟩
    · rw [Submodule.span_empty] at hsp
      rw [← hsp]; exact ⟨⟨0, by simp⟩⟩
    · exact ⟨⟨x, hsp.symm⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

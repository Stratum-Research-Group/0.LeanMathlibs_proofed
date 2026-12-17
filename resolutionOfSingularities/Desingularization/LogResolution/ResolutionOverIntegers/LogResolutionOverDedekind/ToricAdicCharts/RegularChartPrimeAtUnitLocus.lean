import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularLocalFibers
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularLocalCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MaximalIdealSquare
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.SncChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfQuotientSpanSingleton
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

theorem existsRegularChartPrimeAtUnitLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsRegularChartPrimeAtUnitLocus Λ := by
  intro p _ κ _ _ red ee m₀ sb tb ph hB K _ _ _ π m D V A r Q e α β hnu hV hAV T hBd hSn R hR hαR hCS u hu hRu hαu
  classical
  haveI : IsNoetherianRing A := T.noeth
  haveI : IsNoetherianRing T.S := T.T.noeth
  obtain ⟨PR, hPR, rfl⟩ := id hR
  obtain ⟨Pu, hPu, rfl⟩ := id hu
  haveI := hPR
  haveI := hPu
  letI : Algebra A (localizationAt A PR) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A PR)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A PR) PR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hPR (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A PR)
  haveI : IsLocalRing (localizationAt A PR) := IsLocalization.AtPrime.isLocalRing (localizationAt A PR) PR
  haveI : IsNoetherianRing (localizationAt A PR) := IsLocalization.isNoetherianRing PR.primeCompl _ T.noeth
  letI iAu : Algebra A (localizationAt A Pu) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A Pu)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A Pu) Pu := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hPu (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A Pu)
  haveI : IsLocalRing (localizationAt A Pu) := IsLocalization.AtPrime.isLocalRing (localizationAt A Pu) Pu
  haveI : IsNoetherianRing (localizationAt A Pu) := IsLocalization.isNoetherianRing Pu.primeCompl _ T.noeth
  obtain ⟨z, hz, ⟨hpz, hαz⟩, φ, hloc, hflat, hcomp⟩ :=
    existsFlatLocalBoundaryMap Λ p κ red ee m₀ sb tb ph hB K A Q e α β T _ hR hαR
  haveI := hloc
  have hBoundaryPrime : IsBoundaryPrime T.T z := ⟨hpz, hαz⟩
  letI := algebraMonoidAlgebra T.T.toToricFPair
  have H := boundaryPrimeFlatToricHypotheses p Q T.S T.T z hBoundaryPrime
  haveI : IsNoetherianRing (LocalizationAt z) := IsLocalization.isNoetherianRing z.primeCompl _ T.T.noeth
  haveI : IsLocalRing (LocalizationQuotient z T.T.boundaryEquation) := MonomialIdealExpansion.isLocalRing_localizationQuotient H
  haveI : IsNoetherianRing (LocalizationQuotient z T.T.boundaryEquation) := Ideal.Quotient.isNoetherianRing _
  have happ := LogCoordinates.exists_sub_mem_maximalIdeal_sq T PR z hBoundaryPrime φ hcomp
  obtain ⟨⟨s, -, -, hsch, hVeq⟩, -⟩ := hV
  have hRV : localizationAt A PR ∈ V := hAV hR
  rw [hVeq] at hRV
  obtain ⟨A', hA's, hRA'⟩ := Set.mem_iUnion₂.mp hRV
  have hG := isRegularAlgebra_localCompletion_of_mem_spec hB A' (hsch A' hA's) (localizationAt A PR) hRA'
  letI : Algebra (localizationAt A PR) (localizationAt A Pu) := (Subalgebra.inclusion hRu).toRingHom.toAlgebra
  haveI := isLocalization_of_localizationAt_le A PR Pu hRu
  set pp : Ideal (localizationAt A PR) := (maximalIdeal (localizationAt A Pu)).comap (Subalgebra.inclusion hRu).toRingHom with hpp
  haveI : pp.IsPrime := Ideal.comap_isPrime _ _
  have hureg : IsRegularLocalRing (localizationAt A Pu) := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts.isRegularLocalRing_of_isSncAt (hSn _ hu hαu).1
  have hp : IsRegularLocalRing (Localization.AtPrime pp) :=
    @IsRegularLocalRing.of_ringEquiv _ _ hureg _ _
      (IsLocalization.algEquiv pp.primeCompl (localizationAt A Pu) (Localization.AtPrime pp)).toRingEquiv
  obtain ⟨w, hw, hwp, hwreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus.exists_comap_eq_isRegularLocalRing_of_flat φ hflat happ hG pp hp
  let P' : Ideal (LocalizationAt z) := w.comap (Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.boundaryEquation}))
  haveI hP'p : P'.IsPrime := Ideal.comap_isPrime _ w
  letI := (AdicQuotientLocalization.quotientToLocalization (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation) P').toAlgebra
  haveI : IsLocalization w.primeCompl (LocalizationQuotient P' (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation)) :=
    AdicQuotientLocalization.isLocalization_quotientToLocalization (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation) w
  have hOO : IsRegularLocalRing (LocalizationQuotient P' (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation)) :=
    @IsRegularLocalRing.of_ringEquiv _ _ hwreg _ _
      (IsLocalization.algEquiv w.primeCompl (Localization.AtPrime w) (LocalizationQuotient P' (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation))).toRingEquiv
  have hFFP : algebraMap T.S (LocalizationAt z) T.T.boundaryEquation ∈ P' := by
    show Ideal.Quotient.mk _ _ ∈ w
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact w.zero_mem
  have ht : algebraMap (LocalizationAt z) (Localization.AtPrime P') (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation) ∈
      maximalIdeal (Localization.AtPrime P') := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hFFP
  have hA1 := (flatness_of_isBoundaryPrime T.T z hBoundaryPrime).1 ∅ ⟨Set.empty_subset _, fun a ha => ha.elim⟩
  have hMI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) ∅ = ⊥ := by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
  have hreg0 : IsSMulRegular (LocalizationAt z) (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation) := by
    intro x y hxy
    have hxy' : algebraMap T.S (LocalizationAt z) T.T.boundaryEquation * (x - y) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr hxy
    have := hA1 (x - y) (by rw [hMI, hxy']; exact Ideal.zero_mem _)
    rw [hMI, Ideal.mem_bot] at this
    exact sub_eq_zero.mp this
  have hreg : IsSMulRegular (Localization.AtPrime P')
      (algebraMap (LocalizationAt z) (Localization.AtPrime P') (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation)) :=
    hreg0.of_flat
  haveI : IsNoetherianRing (Localization.AtPrime P') := IsLocalization.isNoetherianRing P'.primeCompl _ inferInstance
  haveI : IsLocalRing (LocalizationQuotient P' (algebraMap T.S (LocalizationAt z) T.T.boundaryEquation)) := hOO.toIsLocalRing
  have hBreg : IsRegularLocalRing (Localization.AtPrime P') := (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularLocalRing_of_quotient_span_singleton ht hreg hOO).1
  let PS : Ideal T.S := P'.comap (algebraMap T.S (LocalizationAt z))
  haveI hPS : PS.IsPrime := Ideal.comap_isPrime _ _
  refine ⟨PS, hPS, ?_, fun q => ?_⟩
  · exact @IsRegularLocalRing.of_ringEquiv _ _ hBreg _ _
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization z.primeCompl P').symm.toRingEquiv
  · have hq : unitMonomial e (q : Fin r → ℤ) ∈ localizationAt A PR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A PR (T.emem q q.2)
    have hqu : unitMonomial e (q : Fin r → ℤ) ∈ localizationAt A Pu := hRu hq
    have hφq : φ ⟨unitMonomial e q, hq⟩ =
        Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) (T.T.χ (Multiplicative.ofAdd q))) :=
      hcomp ⟨unitMonomial e q, T.emem q q.2⟩ hq _ (T.echi q)
    have h1 : T.T.χ (Multiplicative.ofAdd q) ∈ PS ↔ φ ⟨unitMonomial e q, hq⟩ ∈ w := by
      rw [hφq]; exact Iff.rfl
    have h2 : φ ⟨unitMonomial e q, hq⟩ ∈ w ↔ (⟨unitMonomial e q, hq⟩ : localizationAt A PR) ∈ pp := by
      rw [← hwp]; exact Iff.rfl
    have h3 : (⟨unitMonomial e q, hq⟩ : localizationAt A PR) ∈ pp ↔ (⟨unitMonomial e q, hqu⟩ : localizationAt A Pu) ∈ maximalIdeal (localizationAt A Pu) :=
      Iff.rfl
    have h4 : IsUnitIn (localizationAt A Pu) (unitMonomial e (q : Fin r → ℤ)) ↔ IsUnit (⟨unitMonomial e q, hqu⟩ : localizationAt A Pu) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit ⟨_, hqu⟩
    rw [h1, h2, h3, h4, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

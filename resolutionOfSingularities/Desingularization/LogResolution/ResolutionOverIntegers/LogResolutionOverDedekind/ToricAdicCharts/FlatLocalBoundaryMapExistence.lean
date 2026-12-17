import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FlatLocalBoundaryMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLocalMapToToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicQuotientLocalization in
theorem existsFlatLocalBoundaryMap (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsFlatLocalBoundaryMap Λ := by
  intro p _ κ _ _ red ee m sb t ph _hB K _ _ _ A r Q e α β T R hR hN
  obtain ⟨P, hP, rfl⟩ := hR
  haveI := hP
  haveI : IsNoetherianRing A := T.noeth
  haveI : IsNoetherianRing T.S := T.T.noeth
  let x : A := ⟨unitMonomial e α, T.emem α T.αmem⟩
  let τ : T.S ⧸ Ideal.span {T.T.boundaryEquation} := Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) T.T.uniformizerCharacter
  have hxP : x ∈ P := by
    by_contra h
    exact hN.2 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP x).2 h)
  have h2 : ∀ n : ℕ, ∀ b : T.S ⧸ Ideal.span {T.T.boundaryEquation}, ∃ a : A, b - T.O.ι a ∈ Ideal.span {τ ^ n} := by
    intro n b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, w, hw⟩ := (T.O.modπ n).1 s
    exact ⟨a, Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ w, by rw [hw, map_mul, map_pow]; ring⟩⟩
  have h3 : ∀ n : ℕ, ∀ a : A, T.O.ι a ∈ Ideal.span {τ ^ n} → a ∈ Ideal.span {x} ^ n := by
    intro n a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (T.O.modπ n).2 a ⟨w, by rw [← hc, map_mul, map_pow]; ring⟩
  have hcomp : IsAdicComplete (Ideal.span {τ}) (T.S ⧸ Ideal.span {T.T.boundaryEquation}) :=
    isAdicComplete_quotient_span_sub_mul (p : T.S) T.T.uniformizerCharacter T.T.g T.T.boundaryEquation rfl T.T.isAdicComplete
  have hflat : T.O.ι.Flat := flat_of_quotient_pow_equiv_of_isAdicComplete T.O.ι x τ T.O.hπ h2 h3 hcomp
  obtain ⟨Z, hZ, hZP, hτZ⟩ := exists_isPrime_comap_eq_and_mem T.O.ι x τ (fun b => by simpa using h2 1 b)
    (fun a ha => by simpa using h3 1 a (by simpa using ha)) P hxP
  haveI := hZ
  refine ⟨Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation})), inferInstance, ⟨?_, hτZ⟩, ?_⟩
  · show Ideal.Quotient.mk _ (p : T.S) ∈ Z
    have hpg : Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) (p : T.S) = τ * Ideal.Quotient.mk _ T.T.g := by
      rw [← map_mul, Ideal.Quotient.eq]; exact Ideal.subset_span rfl
    rw [hpg]; exact Z.mul_mem_right _ hτZ
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  let e1 : localizationAt A P ≃ₐ[A] Localization.AtPrime P := IsLocalization.algEquiv P.primeCompl _ _
  let L := Localization.localRingHom P Z T.O.ι hZP.symm
  letI := (quotientToLocalization T.T.boundaryEquation (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation})))).toAlgebra
  haveI : IsLocalization Z.primeCompl (LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}))) T.T.boundaryEquation) :=
    isLocalization_quotientToLocalization T.T.boundaryEquation Z
  let e2 : Localization.AtPrime Z ≃ₐ[T.S ⧸ Ideal.span {T.T.boundaryEquation}]
      LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}))) T.T.boundaryEquation :=
    IsLocalization.algEquiv Z.primeCompl _ _
  let f1 : localizationAt A P →+* Localization.AtPrime P := e1.toRingEquiv
  let f2 : Localization.AtPrime Z →+* LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}))) T.T.boundaryEquation := e2.toRingEquiv
  haveI h1 : IsLocalHom f1 := isLocalHom_ringEquiv e1.toRingEquiv
  haveI h2' : IsLocalHom f2 := isLocalHom_ringEquiv e2.toRingEquiv
  haveI hL : IsLocalHom L := Localization.isLocalHom_localRingHom _ _ _ _
  refine ⟨(f2.comp L).comp f1, ?_, ?_, ?_⟩
  · exact RingHom.isLocalHom_comp _ _
  · exact RingHom.Flat.comp (RingHom.Flat.of_bijective e1.toRingEquiv.bijective)
      (RingHom.Flat.comp (RingHom.Flat.localRingHom hflat Z P hZP.symm)
        (RingHom.Flat.of_bijective e2.toRingEquiv.bijective))
  · intro a ha s hs
    have h0 : (⟨(a : K), ha⟩ : localizationAt A P) = algebraMap A (localizationAt A P) a := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, h0]
    have k1 : e1 (algebraMap A (localizationAt A P) a) = algebraMap A (Localization.AtPrime P) a := e1.commutes a
    have k2 : L (algebraMap A (Localization.AtPrime P) a) =
        algebraMap (T.S ⧸ Ideal.span {T.T.boundaryEquation}) (Localization.AtPrime Z) (T.O.ι a) :=
      Localization.localRingHom_to_map _ _ _ _ a
    have k3 : e2 (algebraMap (T.S ⧸ Ideal.span {T.T.boundaryEquation}) (Localization.AtPrime Z) (T.O.ι a)) =
        quotientToLocalization T.T.boundaryEquation (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}))) (T.O.ι a) := e2.commutes _
    change e2 (L (e1 (algebraMap A (localizationAt A P) a))) = _
    refine (congrArg (fun y => e2 (L y)) k1).trans ((congrArg e2 k2).trans (k3.trans ?_))
    rw [hs]
    exact quotientToLocalization_mk _ _ _

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

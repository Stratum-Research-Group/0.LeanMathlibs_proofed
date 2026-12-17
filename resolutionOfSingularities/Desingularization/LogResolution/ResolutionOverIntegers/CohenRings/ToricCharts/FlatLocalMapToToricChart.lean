import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicFlatnessCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

namespace AdicQuotientLocalization

noncomputable def quotientToLocalization {S : Type u} [CommRing S] (FF : S) (z : Ideal S) [z.IsPrime] :
    S ⧸ Ideal.span {FF} →+* LocalizationQuotient z FF :=
  Ideal.quotientMap _ (algebraMap S (Localization.AtPrime z))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.mem_comap.2 (Ideal.subset_span rfl))))

theorem quotientToLocalization_mk {S : Type u} [CommRing S] (FF : S) (z : Ideal S) [z.IsPrime] (s : S) :
    quotientToLocalization FF z (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime z) s) :=
  Ideal.quotientMap_mk

theorem isLocalization_quotientToLocalization {S : Type u} [CommRing S] (FF : S) (Z : Ideal (S ⧸ Ideal.span {FF})) [Z.IsPrime] :
    letI := (quotientToLocalization FF (Z.comap (Ideal.Quotient.mk (Ideal.span {FF})))).toAlgebra
    IsLocalization Z.primeCompl (LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {FF}))) FF) := by
  letI := (quotientToLocalization FF (Z.comap (Ideal.Quotient.mk (Ideal.span {FF})))).toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun w => ?_, fun {b1 b2} h => ?_⟩
  · obtain ⟨b, hb⟩ := y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hs : s ∈ (Z.comap (Ideal.Quotient.mk (Ideal.span {FF}))).primeCompl := hb
    show IsUnit (quotientToLocalization FF _ (Ideal.Quotient.mk _ s))
    rw [quotientToLocalization_mk]
    exact (IsLocalization.map_units (Localization.AtPrime _) (⟨s, hs⟩ : (Z.comap _).primeCompl)).map _
  · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨⟨s, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Z.comap (Ideal.Quotient.mk (Ideal.span {FF}))).primeCompl u
    refine ⟨⟨Ideal.Quotient.mk _ s, ⟨Ideal.Quotient.mk _ (t : S), t.2⟩⟩, ?_⟩
    show _ * quotientToLocalization FF _ (Ideal.Quotient.mk _ (t : S)) = quotientToLocalization FF _ (Ideal.Quotient.mk _ s)
    rw [quotientToLocalization_mk, quotientToLocalization_mk, ← map_mul, IsLocalization.mk'_spec]
  · obtain ⟨s1, rfl⟩ := Ideal.Quotient.mk_surjective b1
    obtain ⟨s2, rfl⟩ := Ideal.Quotient.mk_surjective b2
    change quotientToLocalization FF _ (Ideal.Quotient.mk _ s1) = quotientToLocalization FF _ (Ideal.Quotient.mk _ s2) at h
    rw [quotientToLocalization_mk, quotientToLocalization_mk, Ideal.Quotient.eq, ← map_sub, Ideal.mem_span_singleton'] at h
    obtain ⟨w, hw⟩ := h
    obtain ⟨⟨u, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Z.comap (Ideal.Quotient.mk (Ideal.span {FF}))).primeCompl w
    have e1 : algebraMap S (Localization.AtPrime (Z.comap (Ideal.Quotient.mk (Ideal.span {FF})))) (u * FF) =
        algebraMap S _ ((t : S) * (s1 - s2)) := by
      rw [map_mul, map_mul, ← hw, ← IsLocalization.mk'_spec (Localization.AtPrime _) u t]
      ring
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := (Z.comap (Ideal.Quotient.mk (Ideal.span {FF}))).primeCompl) e1
    refine ⟨⟨Ideal.Quotient.mk _ ((c : S) * t), (Z.comap _).primeCompl.mul_mem c.2 t.2⟩, ?_⟩
    show Ideal.Quotient.mk _ ((c : S) * t) * Ideal.Quotient.mk _ s1 = Ideal.Quotient.mk _ ((c : S) * t) * Ideal.Quotient.mk _ s2
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    have : (c : S) * t * s1 - c * t * s2 = c * u * FF := by linear_combination hc.symm
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem isLocalHom_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) : IsLocalHom (e : R →+* S) :=
  ⟨fun a ha => by simpa using ha.map (e.symm : S →+* R)⟩

end AdicQuotientLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicQuotientLocalization in
theorem existsFlatLocalMapToToricChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsFlatLocalMapToToricChart Λ := by
  intro p _ κ _ _ red ee m sb t ph _hB K _ _ _ A r Q e α T R hR hN
  obtain ⟨P, hP, rfl⟩ := hR
  haveI := hP
  haveI : IsNoetherianRing A := T.noeth
  haveI : IsNoetherianRing T.S := T.T.noeth
  let x : A := ⟨unitMonomial e α, T.emem α T.αint.1⟩
  let τ : T.S ⧸ Ideal.span {T.T.definingElement} := Ideal.Quotient.mk (Ideal.span {T.T.definingElement}) T.T.interiorCharacter
  have hxP : x ∈ P := by
    by_contra h
    exact hN.2 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP x).2 h)
  have h2 : ∀ n : ℕ, ∀ b : T.S ⧸ Ideal.span {T.T.definingElement}, ∃ a : A, b - T.O.ι a ∈ Ideal.span {τ ^ n} := by
    intro n b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, w, hw⟩ := (T.O.modπ n).1 s
    exact ⟨a, Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ w, by rw [hw, map_mul, map_pow]; ring⟩⟩
  have h3 : ∀ n : ℕ, ∀ a : A, T.O.ι a ∈ Ideal.span {τ ^ n} → a ∈ Ideal.span {x} ^ n := by
    intro n a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (T.O.modπ n).2 a ⟨w, by rw [← hc, map_mul, map_pow]; ring⟩
  have hcomp : IsAdicComplete (Ideal.span {τ}) (T.S ⧸ Ideal.span {T.T.definingElement}) :=
    isAdicComplete_quotient_span_sub_mul (p : T.S) T.T.interiorCharacter T.T.g T.T.definingElement rfl T.T.isAdicComplete_span_p_interiorCharacter
  have hflat : T.O.ι.Flat := flat_of_quotient_pow_equiv_of_isAdicComplete T.O.ι x τ T.O.hπ h2 h3 hcomp
  obtain ⟨Z, hZ, hZP, hτZ⟩ := exists_isPrime_comap_eq_and_mem T.O.ι x τ (fun b => by simpa using h2 1 b)
    (fun a ha => by simpa using h3 1 a (by simpa using ha)) P hxP
  haveI := hZ
  refine ⟨Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement})), inferInstance, ⟨?_, hτZ⟩, ?_⟩
  · show Ideal.Quotient.mk _ (p : T.S) ∈ Z
    have hpg : Ideal.Quotient.mk (Ideal.span {T.T.definingElement}) (p : T.S) = τ * Ideal.Quotient.mk _ T.T.g := by
      rw [← map_mul, Ideal.Quotient.eq]; exact Ideal.subset_span rfl
    rw [hpg]; exact Z.mul_mem_right _ hτZ
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  let e1 : localizationAt A P ≃ₐ[A] Localization.AtPrime P := IsLocalization.algEquiv P.primeCompl _ _
  let L := Localization.localRingHom P Z T.O.ι hZP.symm
  letI := (quotientToLocalization T.T.definingElement (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement})))).toAlgebra
  haveI : IsLocalization Z.primeCompl (LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement}))) T.T.definingElement) :=
    isLocalization_quotientToLocalization T.T.definingElement Z
  let e2 : Localization.AtPrime Z ≃ₐ[T.S ⧸ Ideal.span {T.T.definingElement}]
      LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement}))) T.T.definingElement :=
    IsLocalization.algEquiv Z.primeCompl _ _
  let f1 : localizationAt A P →+* Localization.AtPrime P := e1.toRingEquiv
  let f2 : Localization.AtPrime Z →+* LocalizationQuotient (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement}))) T.T.definingElement := e2.toRingEquiv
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
        algebraMap (T.S ⧸ Ideal.span {T.T.definingElement}) (Localization.AtPrime Z) (T.O.ι a) :=
      Localization.localRingHom_to_map _ _ _ _ a
    have k3 : e2 (algebraMap (T.S ⧸ Ideal.span {T.T.definingElement}) (Localization.AtPrime Z) (T.O.ι a)) =
        quotientToLocalization T.T.definingElement (Z.comap (Ideal.Quotient.mk (Ideal.span {T.T.definingElement}))) (T.O.ι a) := e2.commutes _
    change e2 (L (e1 (algebraMap A (localizationAt A P) a))) = _
    refine (congrArg (fun y => e2 (L y)) k1).trans ((congrArg e2 k2).trans (k3.trans ?_))
    rw [hs]
    exact quotientToLocalization_mk _ _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

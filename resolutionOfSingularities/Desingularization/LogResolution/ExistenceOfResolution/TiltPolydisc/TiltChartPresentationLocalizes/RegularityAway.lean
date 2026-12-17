import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersRingEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.RegularityAway
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isLocalization_primeCompl_congr {R X : Type u} [CommRing R] [CommRing X] [Algebra R X] (P Q : Ideal R) [P.IsPrime]
    [Q.IsPrime] (hPQ : P = Q) (h : IsLocalization P.primeCompl X) : IsLocalization Q.primeCompl X := by
  subst hPQ
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.regular_localizationAway {S' : Type u} [CommRing S'] (h F : S') (z : Ideal S') (hFz : F ∈ z) (hh : h ∉ z)
    {s : ℕ} (x : Fin s → S') (hz' : (z.map (Ideal.Quotient.mk (Ideal.span {F}))).IsPrime)
    (hreg : letI := hz'; IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {F})))))
    (hx : letI := hz'; _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime (z.map (Ideal.Quotient.mk
      (Ideal.span {F})))) (Ideal.Quotient.mk (Ideal.span {F}) (x i)))) :
    ∃ (hz'' : ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap S' (Localization.Away h) F}))).IsPrime),
      letI := hz''
      IsRegularLocalRing (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap S' (Localization.Away h) F})))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap S' (Localization.Away h) F}))))
        (Ideal.Quotient.mk (Ideal.span {algebraMap S' (Localization.Away h) F}) (algebraMap S' _ (x i)))) := by
  have := hz'
  set S'' := Localization.Away h
  set J' : Ideal S' := Ideal.span {F}
  set J'' : Ideal S'' := Ideal.span {algebraMap S' S'' F}
  have hJ : J'.map (algebraMap S' S'') = J'' := by
    simp only [J', J'', Ideal.map_span, Set.image_singleton]
  have hle : J' ≤ J''.comap (algebraMap S' S'') := Ideal.map_le_iff_le_comap.1 hJ.le
  let φ : S' ⧸ J' →+* S'' ⧸ J'' := Ideal.quotientMap J'' (algebraMap S' S'') hle
  letI : Algebra (S' ⧸ J') (S'' ⧸ J'') := φ.toAlgebra
  have hcomp : (Ideal.Quotient.mk J'').comp (algebraMap S' S'') = (algebraMap (S' ⧸ J') (S'' ⧸ J'')).comp
      (Ideal.Quotient.mk J') := by
    ext a
    simp [RingHom.algebraMap_toAlgebra, φ]
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk J' h)) (S'' ⧸ J'') := by
    have := IsLocalization.of_surjective (Submonoid.powers h) S'' (Ideal.Quotient.mk J')
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J'') Ideal.Quotient.mk_surjective hcomp
      (by rw [Ideal.mk_ker, Ideal.mk_ker, hJ])
    rwa [Submonoid.map_powers] at this
  set Z' := z.map (Ideal.Quotient.mk J')
  have hJz : J' ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hFz)
  have hhZ : Ideal.Quotient.mk J' h ∉ Z' := fun hm => hh ((Ideal.mem_quotient_iff_mem hJz).1 hm)
  have hd : Disjoint ((Submonoid.powers (Ideal.Quotient.mk J' h) : Submonoid (S' ⧸ J')) : Set (S' ⧸ J')) ↑Z' := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ hm
    exact hhZ (hz'.mem_of_pow_mem e hm)
  have hT : (z.map (algebraMap S' S'')).map (Ideal.Quotient.mk J'') = Z'.map (algebraMap (S' ⧸ J') (S'' ⧸ J'')) := by
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  have hTp : ((z.map (algebraMap S' S'')).map (Ideal.Quotient.mk J'')).IsPrime := by
    rw [hT]
    exact IsLocalization.isPrime_of_isPrime_disjoint _ _ Z' hz' hd
  refine ⟨hTp, ?_⟩
  set T := (z.map (algebraMap S' S'')).map (Ideal.Quotient.mk J'')
  have hc : T.comap (algebraMap (S' ⧸ J') (S'' ⧸ J'')) = Z' := by
    rw [hT]
    exact IsLocalization.under_map_of_isPrime_disjoint _ _ hz' hd
  letI : Algebra (S' ⧸ J') (Localization.AtPrime T) :=
    ((algebraMap (S'' ⧸ J'') (Localization.AtPrime T)).comp (algebraMap (S' ⧸ J') (S'' ⧸ J''))).toAlgebra
  letI : SMul (S' ⧸ J') (Localization.AtPrime T) := Algebra.toSMul
  have : IsScalarTower (S' ⧸ J') (S'' ⧸ J'') (Localization.AtPrime T) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAt : IsLocalization Z'.primeCompl (Localization.AtPrime T) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isLocalization_primeCompl_congr _ _ hc (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (Ideal.Quotient.mk J' h)) (Localization.AtPrime T) T)
  let e : Localization.AtPrime Z' ≃ₐ[S' ⧸ J'] Localization.AtPrime T :=
    IsLocalization.algEquiv Z'.primeCompl _ _
  refine ⟨IsRegularLocalRing.of_ringEquiv e.toRingEquiv, ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.isPartOfRegularSystemOfParameters_map_ringEquiv e.toRingEquiv _ hx
  convert this using 2 with i
  change _ = e (algebraMap (S' ⧸ J') (Localization.AtPrime Z') (Ideal.Quotient.mk J' (x i)))
  rw [e.commutes]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.RegularityAway

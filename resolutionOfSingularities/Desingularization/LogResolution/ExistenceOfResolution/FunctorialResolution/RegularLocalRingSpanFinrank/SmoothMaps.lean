import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
open AlgebraicGeometry CategoryTheory IsLocalRing TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_of_smooth_over_field (k S : Type u) [Field k] [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    (Q : Ideal S) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  let f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k S))
  have : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  let x : PrimeSpectrum S := ⟨Q, inferInstance⟩
  have h := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth f x
  have : IsLocalization.AtPrime ((Spec.structureSheaf S).presheaf.stalk x) Q :=
    StructureSheaf.IsLocalization.to_stalk S x
  let e := IsLocalization.algEquiv Q.primeCompl ((Spec.structureSheaf S).presheaf.stalk x)
    (Localization.AtPrime Q)
  exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_quotient_congr {S : Type u} [CommRing S] (I : Ideal S) {P P' : Ideal S} [P.IsPrime] [P'.IsPrime]
    (h : P = P') :
    IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap S (Localization.AtPrime P))) →
      IsRegularLocalRing (Localization.AtPrime P' ⧸ I.map (algebraMap S (Localization.AtPrime P'))) := by
  subst h
  exact id

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_fiber_of_smooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (P : Ideal S) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P ⧸
      ((P.comap (algebraMap R S)).map (algebraMap R S)).map (algebraMap S (Localization.AtPrime P))) := by
  set p := P.comap (algebraMap R S) with hp
  let p' : PrimeSpectrum R := ⟨p, inferInstance⟩
  let E := PrimeSpectrum.preimageEquivFiber R S p'
  let q : (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' {p'} :=
    ⟨⟨P, inferInstance⟩, PrimeSpectrum.ext rfl⟩
  let Q := E q
  have hQ : Q.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = P := by
    have := congrArg (fun z => z.1.asIdeal) (E.symm_apply_apply q)
    exact this
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_of_smooth_over_field p.ResidueField (p.Fiber S) Q.asIdeal
  let e := Ideal.Fiber.algEquivAux₂ p Q.asIdeal
  have h2 := @IsRegularLocalRing.of_ringEquiv _ _ h1 _ _ e.toRingEquiv
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_quotient_congr _ hQ h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_iff_comap_of_smooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.Smooth R S] (P : Ideal S) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap R S))) ↔
      IsRegularLocalRing (Localization.AtPrime P) := by
  set p := P.comap (algebraMap R S) with hp
  have : P.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p P
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have hF := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_fiber_of_smooth (R := R) P
  have hmap : (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) =
      (p.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime P)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    exact Localization.localRingHom_to_map _ _ _ hp _
  rw [← hmap] at hF
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber _ _ hF

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps

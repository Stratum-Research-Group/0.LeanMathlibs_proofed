import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.coordinateMap_etale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (hft : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).FiniteType) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).Etale := by
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).toAlgebra
  have h1 : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale C
  have hf : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)) ?_
    rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp (Int.castRingHom _) = Int.castRingHom _ from RingHom.ext_int _ _]
    exact hft
  have h2 : Algebra.FinitePresentation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := RingHom.FinitePresentation.of_finiteType.1 hf
  exact RingHom.etale_algebraMap.2 { }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_quotient_prime (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (hft : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).FiniteType) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hs : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp MvPolynomial.C)).Smooth :=
    RingHom.Smooth.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.smooth_polynomialToModP_comp_C
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.coordinateMap_etale C hft)).2
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) :=
    Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.polynomialToModP.{u} (p := p) (n := n)).comp MvPolynomial.C)))
  have : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact hs
  let x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S := ⟨P, inferInstance⟩
  have h := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth f x
  have : IsLocalization.AtPrime ((Spec.structureSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).presheaf.stalk x) P :=
    StructureSheaf.IsLocalization.to_stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) x
  let e := IsLocalization.algEquiv P.primeCompl ((Spec.structureSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).presheaf.stalk x)
    (Localization.AtPrime P)
  exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.intCast_finiteType_quotient_prime (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType) : (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)).FiniteType := by
  obtain ⟨f, hf⟩ := hft
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.finiteType_reductionHom p S f hf
  have hZ : (Int.castRingHom (ULift.{u} (ZMod p))).FiniteType := RingHom.FiniteType.of_surjective _ (by
    intro x
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective x.down
    exact ⟨z, ULift.down_injective (by simp [hz])⟩)
  rw [show Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.natCast_p_eq_zero_quotient p S)).comp (Int.castRingHom _) from
    RingHom.ext_int _ _]
  exact h1.comp hZ

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient {R : Type u} [CommRing R] [IsNoetherianRing R] (F : R) (P : Ideal (R ⧸ Ideal.span {F}))
    [P.IsPrime] (hP : IsDomain (Localization.AtPrime P)) :
    ∃ h : R, Ideal.Quotient.mk _ h ∉ P ∧ ∀ g : R, h ∣ g → Ideal.Quotient.mk _ g ∉ P →
      IsDomain (Localization.Away g ⧸ Ideal.span {algebraMap R (Localization.Away g) F}) := by
  obtain ⟨hb, hbP, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime P (⊥ : Ideal (R ⧸ Ideal.span {F}))
    (by rw [Ideal.map_bot]; exact Ideal.isPrime_bot)
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective hb
  refine ⟨h, hbP, fun g hg gP => ?_⟩
  let φq : (R ⧸ Ideal.span {F}) →+* (Localization.Away g ⧸ Ideal.span {algebraMap R (Localization.Away g) F}) :=
    Ideal.quotientMap _ (algebraMap R _) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      exact Ideal.subset_span rfl)
  have hA : @IsLocalization.Away _ _ g (Localization.Away g) _ (algebraMap R (Localization.Away g)).toAlgebra := by
    rw [toAlgebra_algebraMap]
    exact Localization.isLocalization
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient g F (algebraMap R (Localization.Away g)) hA _ rfl φq (Ideal.quotientMap_comp_mk _)
  let := φq.toAlgebra
  have hpr := H (Ideal.Quotient.mk _ g) (map_dvd _ hg) gP
    (Localization.Away g ⧸ Ideal.span {algebraMap R (Localization.Away g) F})
  rw [Ideal.map_bot] at hpr
  exact IsDomain.of_bot_isPrime _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity

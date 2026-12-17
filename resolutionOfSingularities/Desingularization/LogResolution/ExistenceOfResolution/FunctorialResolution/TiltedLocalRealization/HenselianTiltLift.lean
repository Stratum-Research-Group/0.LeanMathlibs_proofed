import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.StandardEtaleSections
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.HenselianTiltLift
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.nontrivial_of_perfectValuation {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h2 := congrArg Vp.v h
  rw [map_zero, map_one] at h2
  exact zero_ne_one h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.isUnit_of_not_mem_maximalIdeal {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (a : O)
    (ha : a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp) : IsUnit a := by
  have h1 : Vp.v a = 1 := le_antisymm (Vp.le_one a) (not_lt.1 ha)
  exact isUnit_of_dvd_one (Vp.dvd_of_le 1 a (by rw [h1, map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_tilt_lift_of_etale {A B O : Type u} [CommRing A] [CommRing B] [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (e : A →+* B) (he : e.Etale)
    (τ : (A ⧸ Ideal.span {((p : ℕ) : A)}) →+* O) (Q : Ideal B) [hQ : Q.IsPrime] (hpQ : ((p : ℕ) : B) ∈ Q)
    (hc : Q.comap e = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (τ.comp (Ideal.Quotient.mk _))) :
    ∃ η : (B ⧸ Ideal.span {((p : ℕ) : B)}) →+* O, η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e) = τ := by
  letI : Algebra A B := e.toAlgebra
  haveI : Algebra.Etale A B := RingHom.etale_algebraMap.1 he
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.nontrivial_of_perfectValuation Vp
  have het : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e).Etale := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_quotientMap_of_etale (A := A) (B := B) (Ideal.span {((p : ℕ) : A)}) (Ideal.span {((p : ℕ) : B)}) ?_ _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  haveI hcet : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e))) := HasRingHomProperty.Spec_iff.2 het
  let m : PrimeSpectrum O := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp, inferInstance⟩
  have hQ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem ((p : ℕ) : B) Q hpQ
  let y : PrimeSpectrum (B ⧸ Ideal.span {((p : ℕ) : B)}) := ⟨_, hQ'⟩
  have hm : (Spec.map (CommRingCat.ofHom τ)).base m ∈
      Set.range (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e))).base := by
    refine ⟨y, ?_⟩
    apply PrimeSpectrum.ext
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change _ ∈ (Q.map _).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e) ↔ τ (Ideal.Quotient.mk _ a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) := Ideal.quotientMap_mk
    rw [Ideal.mem_comap, h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem _ Q hpQ, ← Ideal.mem_comap, hc]
    rfl
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_lift_of_standard_etale_sections (L := O) m
    (fun C _ _ _ Q' _ hmQ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.nonempty_section_of_standardEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.isUnit_of_not_mem_maximalIdeal Vp) hac Q' hmQ)
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p e))) (Spec.map (CommRingCat.ofHom τ)) hm
  refine ⟨η, ?_⟩
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hη
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hη)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.HenselianTiltLift

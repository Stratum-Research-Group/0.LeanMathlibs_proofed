import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_globalIdealOfSpec_comap_eq {V : Scheme.{u}} (U : V.affineOpens) {T A : Type u} [CommRing T] [CommRing A]
    (c : Spec (CommRingCat.of T) ⟶ V) (η : T →+* A) (ηU : Γ(V, U) →+* A)
    (h : Spec.map (CommRingCat.ofHom η) ≫ c = Spec.map (CommRingCat.ofHom ηU) ≫ U.2.fromSpec)
    (J : V.IdealSheafData) :
    ∃ I1 : Ideal T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap c) = (I1 : Set T) ∧ I1.map η = (J.ideal U).map ηU := by
  obtain ⟨I1, hI1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap c)
  refine ⟨I1, by rw [hI1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal], ?_⟩
  have e1 : J.comap (Spec.map (CommRingCat.ofHom η) ≫ c) = _root_.Desingularization.Blowup.specIdealSheaf (I1.map η) := by
    rw [Scheme.IdealSheafData.comap_comp, hI1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have e2 : J.comap (Spec.map (CommRingCat.ofHom ηU) ≫ U.2.fromSpec) =
      _root_.Desingularization.Blowup.specIdealSheaf ((J.ideal U).map ηU) := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf J U.2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap (R := Γ(V, U)) ηU (J.ideal U)
  rw [h] at e1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (e1.symm.trans e2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals

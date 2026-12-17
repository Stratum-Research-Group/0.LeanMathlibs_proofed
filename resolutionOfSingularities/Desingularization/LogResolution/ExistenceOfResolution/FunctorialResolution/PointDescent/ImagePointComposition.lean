import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp {A : Type u} [CommRing A] {I J K : Ideal A} (h1 : I = J) (h2 : J = K) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h2).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h1).toRingHom) =
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h1.trans h2)).toRingHom) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext w
  simp [Ideal.quotEquivOfEq_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_rfl {A : Type u} [CommRing A] (I : Ideal A) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (rfl : I = I)).toRingHom) = 𝟙 _ := by
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext w
  simp [Ideal.quotEquivOfEq_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp {V₁ V₂ V₃ : Scheme.{u}} {f : V₁ ⟶ V₂} {g : V₂ ⟶ V₃} {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₁ p} {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₂ p}
    {χ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₃ p} {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} {j₃ : χ₃.S →+* WittVector p O}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver f χ₁ j₁ χ₂ j₂) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver g χ₂ j₂ χ₃ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (f ≫ g) χ₁ j₁ χ₃ j₃ := by
  obtain ⟨h12, e12⟩ := h1
  obtain ⟨h23, e23⟩ := h2
  refine ⟨h12.trans h23, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp h12 h23, ← e23, ← e12]
  simp only [Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp {V₁ V₂ V₃ : Scheme.{u}} {f : V₁ ⟶ V₂} {g : V₂ ⟶ V₃} {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₁ p} {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₂ p}
    {χ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₃ p} {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} {j₃ : χ₃.S →+* WittVector p O}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver f χ₁ j₁ χ₂ j₂) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (f ≫ g) χ₁ j₁ χ₃ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver g χ₂ j₂ χ₃ j₃ := by
  obtain ⟨h12, e12⟩ := h1
  obtain ⟨h13, e13⟩ := h2
  refine ⟨h12.symm.trans h13, ?_⟩
  rw [← e13, ← e12]
  simp only [Category.assoc]
  rw [← Category.assoc (Spec.map _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp h12 (h12.symm.trans h13)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V W : Scheme.{u}} (ν : W ⟶ V) (J : V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (j : χ.S →+* WittVector p O) (χV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (jV : χV.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ν χ j χV jV) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (J.comap ν) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χV jV J := by
  obtain ⟨h, hc⟩ := hI
  obtain ⟨I₁, hI₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf ((J.comap ν).comap χ.c)
  obtain ⟨I₂, hI₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χV.c)
  have hcm := congrArg (fun g => J.comap g) hc
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Scheme.IdealSheafData.comap_comp] at hcm
  rw [hI₁, hI₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap] at hcm
  have hII := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective hcm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp (J.comap ν) χ j I₁ hI₁ (jV (χV.C.equation p)) h (Ideal.quotEquivOfEq h).toRingHom
      (fun w => Ideal.quotEquivOfEq_mk h w),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp J χV jV I₂ hI₂ (jV (χV.C.equation p)) rfl (RingHom.id _) (fun _ => rfl),
    ← Ideal.map_map, hII, RingHom.id_comp]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition

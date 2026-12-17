import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.SupportAndIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.FractionsOutsideSupport
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_openImmersion_outside_support {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (f : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c = D.chart.c ≫ ρ) (y : Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})))
    (hy : D.chart.c y ∉ (X.π.support : Set X.V)) :
    ∃ W : (Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).Opens,
      y ∈ W ∧ IsOpenImmersion (W.ι ≫ Spec.map (CommRingCat.ofHom f)) := by
  obtain ⟨U, hU, hiso⟩ := hO.2.2.1
  have := hiso
  have := D.chart_isOpenImmersion
  have := D.baseChart_isOpenImmersion
  let W : (Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).Opens := (D.chart.c ≫ ρ) ⁻¹ᵁ U
  have hr : Set.range (W.ι ≫ D.chart.c) ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact y.2
  have hc' : IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ⁻¹ᵁ U).ι = W.ι ≫ D.chart.c :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr) := by
    have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ⁻¹ᵁ U).ι) := by
      rw [hc']; infer_instance
    exact IsOpenImmersion.of_comp _ (ρ ⁻¹ᵁ U).ι
  have hcomp : (W.ι ≫ Spec.map (CommRingCat.ofHom f)) ≫ D.baseChart.c =
      IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, hc', Category.assoc, hf2, Category.assoc]
  have : IsOpenImmersion ((W.ι ≫ Spec.map (CommRingCat.ofHom f)) ≫ D.baseChart.c) := by
    rw [hcomp]; infer_instance
  have hoi : IsOpenImmersion (W.ι ≫ Spec.map (CommRingCat.ofHom f)) := IsOpenImmersion.of_comp _ D.baseChart.c
  have hyW : y ∈ W := by
    show ρ (D.chart.c y) ∈ (U : Set Bs.X.V)
    rw [hU]
    intro hm
    apply hy
    rw [hO.2.1, Scheme.IdealSheafData.support_comap]
    exact hm
  exact ⟨W, hyW, hoi⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_fraction_outside_support {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (f : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c = D.chart.c ≫ ρ) (P : PrimeSpectrum (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hP : D.chart.c P ∉ (X.π.support : Set X.V)) (c : D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) :
    ∃ a b, f b ∉ P.asIdeal ∧ c * f b = f a := by
  have : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  obtain ⟨W, hPW, hoi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_openImmersion_outside_support hO D f hf2 P hP
  have hPr : P ∈ Set.range W.ι := by rw [Scheme.Opens.range_ι]; exact hPW
  obtain ⟨w, hw⟩ := hPr
  have hiso : IsIso ((Spec.map (CommRingCat.ofHom f)).stalkMap P) := by
    have h1 : IsIso ((W.ι ≫ Spec.map (CommRingCat.ofHom f)).stalkMap w) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h1
    have h3 : IsIso (W.ι.stalkMap w) := inferInstance
    have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _ ((Spec.map (CommRingCat.ofHom f)).stalkMap (W.ι w)) (W.ι.stalkMap w) h3 h1
    rw [hw] at h2
    exact h2
  have hsurj : Function.Surjective
      (Localization.localRingHom (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal P.asIdeal (CommRingCat.ofHom f).hom rfl) := by
    intro z
    obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso ((Spec.map (CommRingCat.ofHom f)).stalkMap P)).2
      ((Spec.stalkIso (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) P).inv z)
    refine ⟨(Spec.stalkIso (CommRingCat.of (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p})) (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P)).hom t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso
      (Spec.stalkIso (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) P).inv).1
    exact (Scheme.localRingHom_comp_stalkIso_apply (CommRingCat.ofHom f) P t).trans ht
  obtain ⟨z, hz⟩ := hsurj (algebraMap _ (Localization.AtPrime P.asIdeal) c)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal.primeCompl z
  have hfb : f b ∉ P.asIdeal := fun h0 => hb h0
  erw [Localization.localRingHom_mk'] at hz
  have hz' := (IsLocalization.eq_mk'_iff_mul_eq).1 hz.symm
  rw [← map_mul] at hz'
  have hinj : Function.Injective (algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (Localization.AtPrime P.asIdeal)) :=
    IsLocalization.injective (M := P.asIdeal.primeCompl) (Localization.AtPrime P.asIdeal) (by
      intro w hw
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0; apply hw; rw [h0]; exact zero_mem _)
  exact ⟨a, b, hfb, hinj hz'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.FractionsOutsideSupport

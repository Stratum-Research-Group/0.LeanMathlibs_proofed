import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinkingExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.Assembly
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ChartsFromGermShrinking
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartsFromLocalData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.comap_inv_span_singleton {A B : CommRingCat.{u}} (e : A ≅ B) (a : A) :
    Ideal.comap e.inv.hom (Ideal.span {a}) = Ideal.span {e.hom a} := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hx
    obtain ⟨b, hb⟩ := hx
    rw [Ideal.mem_span_singleton']
    refine ⟨e.hom b, ?_⟩
    have hx' : e.hom (e.inv x) = x := by simp
    rw [← hx', ← hb, map_mul]
  · intro x hx
    rw [Ideal.mem_span_singleton'] at hx
    obtain ⟨b, rfl⟩ := hx
    rw [Ideal.mem_comap, map_mul, Ideal.mem_span_singleton']
    exact ⟨e.inv b, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.image_span_singleton_of_bijective {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Bijective φ) (a : A) :
    φ '' (Ideal.span {a} : Set A) = (Ideal.span {φ a} : Set B) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
    exact ⟨φ b, (map_mul φ b a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b', rfl⟩ := hφ.2 b
    exact ⟨b' * a, ⟨b', rfl⟩, map_mul φ b' a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton {Y : Scheme.{u}} {R : Type u} [CommRing R] (c : Spec (CommRingCat.of R) ⟶ Y)
    [IsOpenImmersion c] (g : Γ(Y, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap c) =
      (Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of R)).hom (c.appTop g)} : Set R) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.comap_inv_span_singleton]
  have key : (c.appIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1).hom ((Y.presheaf.map (homOfLE le_top).op) g) = c.appTop g := by
    rw [Scheme.Hom.appIso_hom']
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    have e2 : ∀ h : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ c ⁻¹ᵁ ⊤,
        (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op = 𝟙 _ :=
      fun _ => (Spec (CommRingCat.of R)).presheaf.map_id _
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen]
    erw [e2, Category.comp_id]
    rfl
  rw [key]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.image_span_singleton_of_bijective _ (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.bijective _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps

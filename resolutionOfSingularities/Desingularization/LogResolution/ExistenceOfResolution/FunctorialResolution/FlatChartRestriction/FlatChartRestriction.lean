import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.ringHom_localization_ext {A : Type u} [CommRing A] (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* A) : a = b := by
  have h : ∀ c : ULift.{u} ℤ →+* A, c = (Int.castRingHom A).comp ULift.ringEquiv.toRingHom := by
    intro c
    ext x
    obtain ⟨n⟩ := x
    change c (n : ULift.{u} ℤ) = _
    simp only [map_intCast]
    rfl
  exact IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) ((h _).trans (h _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.hom_spec_localization_ext {X : Scheme.{u}} (f g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) : f = g :=
  ext_to_Spec (CommRingCat.hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.ringHom_localization_ext _ _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.isFlatFF_of_etale (E U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (k : U.I.subscheme ⟶ E.I.subscheme) (hk : Etale k)
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase U := by
  have := hk
  have : Flat (E.I.subschemeι ≫ E.s) := hE
  show Flat (U.I.subschemeι ≫ U.s)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.hom_spec_localization_ext (U.I.subschemeι ≫ U.s) (k ≫ E.I.subschemeι ≫ E.s)]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.ideal_sheaf_eq_of_locally_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IdealEqOfLocallyEq.{u} := by
  intro X I J h
  choose U f hf hx hIJ using h
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Σ x : X, (U x).affineOpens)
    (fun k => haveI := hf k.1; ⟨(f k.1) ''ᵁ k.2.1, k.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · rw [eq_top_iff]
    rintro z -
    obtain ⟨y, hy⟩ := hx z
    obtain ⟨V, hV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.exists_affineOpen_mem y
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨z, V⟩, y, hV, hy⟩
  · rintro ⟨x, V⟩
    have := hf x
    have e1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I (f x) V
    have e2 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J (f x) V
    rw [hIJ x] at e1
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((f x).appIso V.1).inv).2 (e1.symm.trans e2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.isFlatFF_of_etale_open_restriction : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatOverBaseOfEtale.{u} p := by
  intro E U al F a ι hE ha hι hU
  have : Flat (E.I.subschemeι ≫ E.s) := hE
  show Flat (U.I.subschemeι ≫ U.s)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.hom_spec_localization_ext (U.I.subschemeι ≫ U.s) (ι ≫ a ≫ E.I.subschemeι ≫ E.s)]
  infer_instance

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_sheaf_eq_of_locally_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IdealEqOfLocallyEq.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.ideal_sheaf_eq_of_locally_eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isFlatFF_of_etale_open_restriction (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatOverBaseOfEtale.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.isFlatFF_of_etale_open_restriction

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction

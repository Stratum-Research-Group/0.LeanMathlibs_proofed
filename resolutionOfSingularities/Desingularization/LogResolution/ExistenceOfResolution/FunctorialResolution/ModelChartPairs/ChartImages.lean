import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelIdealSpans
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartImages
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (U : Y.Opens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
  (hR : Set.range χ.c.base ⊆ (U : Set Y))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι χ.c (by rw [Scheme.Opens.range_ι]; exact hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen_comp_ι : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR ≫ U.ι = χ.c := IsOpenImmersion.lift_fac _ _ _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.instIsOpenImmersionChartToOpen : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR) := by
  haveI : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR ≫ U.ι) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen_comp_ι]; infer_instance
  exact IsOpenImmersion.of_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR) U.ι

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage : U.toScheme.Opens := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR ''ᵁ ⊤

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) := (isAffineOpen_top _).image_of_isOpenImmersion _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.mem_chartImage (y : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR).base y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR := ⟨y, trivial, rfl⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImageSectionsIso : CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}) ≅ Γ(U.toScheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) :=
  (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).symm ≪≫ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR).appIso ⊤).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* Γ(U.toScheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImageSectionsIso U χ hR).hom.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections_bijective : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImageSectionsIso U χ hR).commRingCatIsoToRingEquiv.bijective

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartImages

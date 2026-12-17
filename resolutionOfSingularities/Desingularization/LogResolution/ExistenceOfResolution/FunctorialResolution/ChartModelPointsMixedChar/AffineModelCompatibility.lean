import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.GlobalSectionsToFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.QuotientChartRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.AffineModelCompatibility
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {W V : Scheme.{u}} (ν : W ⟶ V) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} [IsOpenImmersion χ.c]
  (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
  [IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p})] (hb : Function.Bijective R.doubleChart.ι)
  (f0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S ⧸ Ideal.span {χ.C.equation p}) (hft : f0.FiniteType)
  (hf0 : ∀ c, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) (f0 c) : R.GenericField) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField c)
  (hfrac : ∀ x : R.GenericField, ∃ a ∈ R.doubleChart.R, ∃ b ∈ R.doubleChart.R, b ≠ 0 ∧ x = a / b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_compatible (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) f0 hft hf0 hfrac) MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ) := by
  intro x' a
  let _ : Algebra Γ(Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})), ⊤) ((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x')) :=
    TopCat.Presheaf.algebra_section_stalk _ (⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x', show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x' ∈ (⊤ : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).Opens) from trivial⟩ : (⊤ : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).Opens))
  have hloc := (isAffineOpen_top (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))).isLocalization_stalk ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x', trivial⟩
  have key : MW.φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).stalkMap x').hom) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) f0 hft hf0 hfrac).φ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x')).hom := by
    apply IsLocalization.ringHom_ext ((isAffineOpen_top (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))).primeIdealOf ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x', trivial⟩).asIdeal.primeCompl
    refine RingHom.ext fun s => ?_
    change MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).stalkMap x').hom (((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.germ ⊤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x') trivial).hom s))) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) f0 hft hf0 hfrac).φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x')).hom (((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.germ ⊤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x') trivial).hom s))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ]
    have e1 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).stalkMap x').hom
        (((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.germ ⊤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base x') trivial).hom s) =
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ x' trivial).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).appTop.hom s) :=
      Scheme.Hom.germ_stalkMap_apply _ _ _ _ _
    rw [e1]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso (CommRingCat.of _)).hom.hom s)
    have hs : s = (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom (Ideal.Quotient.mk _ x) := by
      rw [hx]; exact ((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm_apply_apply s).symm
    have h1 := hT x' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb (Ideal.Quotient.mk _ x)) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.inclusion_quotientEquivChartRing R hb _)
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) s = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb (Ideal.Quotient.mk _ x) : R.GenericField) := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField, RingHom.comp_apply]; rw [← hx]; rfl
    rw [h2, ← h1, hs]
    rfl
  exact RingHom.congr_fun key a

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.AffineModelCompatibility

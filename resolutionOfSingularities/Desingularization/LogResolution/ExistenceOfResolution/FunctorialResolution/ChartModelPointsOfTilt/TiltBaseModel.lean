import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ModelsOverPrimeField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.NormalizedBlowupSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltBaseModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.stalk_ringHom_ext {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) {T : Type u}
    [CommRing T] (f g : X.presheaf.stalk x →+* T)
    (h : ∀ a : Γ(X, U), f ((X.presheaf.germ U x hx).hom a) = g ((X.presheaf.germ U x hx).hom a)) : f = g := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.ringHom_ext (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (RingHom.ext h)

variable {p : ℕ} [Fact p.Prime]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.locallyOfFiniteType_tilt {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : LocallyOfFiniteType (tb.e.inv ≫ tb.Vb.s) := by
  have := tb.Vb.lft; infer_instance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.quasiCompact_tilt {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : QuasiCompact (tb.e.inv ≫ tb.Vb.s) := by
  have := tb.Vb.qc; infer_instance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.isSeparated_tilt {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : IsSeparated (tb.e.inv ≫ tb.Vb.s) := by
  have := tb.Vb.separated; infer_instance

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb)
    [IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))]
    (hs : ∀ z : R.SpecialField, ∃ x y, z = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb y) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_injective R hb) hs (tb.e.inv ≫ tb.Vb.s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_compatible {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p}
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
    (hb : Function.Bijective R.doubleChart.ιb) [IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))]
    (hs : ∀ z : R.SpecialField, ∃ x y, z = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb y)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)] (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField)
    (hMY : ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (b : R.doubleChart.Rb) (x : χ.S), R.doubleChart.ιb b = R.quotientPrimeMap (Ideal.Quotient.mk _ x) →
      MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) =
        (b : R.SpecialField)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) MY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom) := by
  intro y a
  have key : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MY y).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).stalkMap y).hom =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).base y) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.stalk_ringHom_ext (isAffineOpen_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) _ trivial
    intro g
    obtain ⟨r, rfl⟩ : ∃ r, (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv.hom r = g :=
      ⟨(Scheme.ΓSpecIso _).hom.hom g, by simp⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.comp_apply]
    have h2 := Scheme.Hom.germ_stalkMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom) ⊤ y trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv.hom (Ideal.Quotient.mk _ x))
    erw [h2]
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MY y (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom) ⁻¹ᵁ ⊤) y trivial).hom
        (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).app ⊤).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv.hom
            (Ideal.Quotient.mk _ x)))) =
        MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) := rfl
    rw [h1, hMY y ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm (R.quotientPrimeMap (Ideal.Quotient.mk _ x))) x
      ((RingEquiv.ofBijective R.doubleChart.ιb hb).apply_symm_apply _)]
    show _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.germ ⊤ _ trivial).hom _))
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToFunctionField_germ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField_apply_germ]
    rfl
  exact congrArg (fun F => F a) key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltBaseModel

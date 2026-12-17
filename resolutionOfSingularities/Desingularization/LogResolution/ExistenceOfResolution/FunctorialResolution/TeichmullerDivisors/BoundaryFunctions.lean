import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.BoundaryColoring
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.TowerDivisorComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.StalkMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.BoundaryFunctions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.not_isUnit_teichmuller_of_lt_one {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (b : O) (hb : Vp.v b < 1) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p b)) := by
  obtain ⟨a0, w, ha0, -, rfl⟩ := hξ
  intro hu
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hs
  obtain ⟨r, hr⟩ := hs
  have h := congrArg (WittVector.constantCoeff (p := p) (R := O)) hr
  simp only [map_mul, map_add, map_sub, map_one, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h
  have h1 : (1 : O) = b * s.coeff 0 - r.coeff 0 * a0 := by rw [h]; ring
  have hv := Vp.v.map_sub (b * s.coeff 0) (r.coeff 0 * a0)
  rw [← h1, map_one, map_mul, map_mul] at hv
  have e1 : Vp.v b * Vp.v (s.coeff 0) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Vp.le_one _)) hb
  have e2 : Vp.v (r.coeff 0) * Vp.v a0 < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) ha0
  exact absurd hv (not_le.2 (max_lt e1 e2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.vanishingOnComponent_boundaryFunction {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) (x : (U.T2.level κ.L').2.V) (m : Fin (U.T2.level κ.L').1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x m
      ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) := by
  intro x' h hx'
  have hB := (U.T2.level κ.L').2.crs.2.2.2.2.2.2.2.2.2.1
  have hs : x' ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) := hB ▸ Set.mem_iUnion.2 ⟨m, hx'⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.divisor_eq_comap_after_upgrade_run Tr κ Er U hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.mem_support_comap_span_iff] at hs
  rw [← CommRingCat.comp_apply]
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  exact hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.powerSeriesImage_boundaryFunction_eq {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants}
    {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (ρ : WittVector p O)
    (ψ : (U.T2.level κ.L').2.V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))
    (hψm : Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage χ Jg ρ Er.boundaryFunction = ψ ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage
  rw [← hψm, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.globalSections_specMap_comp_fromSpecStalk]
  exact (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p)))).inv_hom_id_apply _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.BoundaryFunctions

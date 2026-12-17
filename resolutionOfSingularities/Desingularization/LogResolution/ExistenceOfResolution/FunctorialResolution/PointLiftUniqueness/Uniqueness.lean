import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.StalkMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.basicOpen_le_complement_support {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    (U.T2.level κ.L').2.V.basicOpen (U.secondTowerToBase.appTop Er.boundaryFunction) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π := by
  intro z hz
  show z ∉ ((U.T2.level κ.L').2.π.support : Set _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  have h1 := hz
  rw [← Scheme.preimage_basicOpen_top] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.point_lift_uniqueness (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.PointLiftUniqueness.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv O _ _ _ Vp hAC hSF χ' j' hch' himg1 hU hτ0 hτm
    φ0 hloc hval hI j hj himg h hc ψ hψloc hψ
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses hH
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  set e : (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    (Ideal.quotEquivOfEq h).toRingHom with he
  have hrng : U.secondTowerToBase.base x ∈ Set.range χ.c.base := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨z', hz'⟩ := hrng
  have hψM : Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.specMap_comp_fromSpecStalk_eq_of_openImmersion χ.c z' _ hz' hc (ψ.comp (U.secondTowerToBase.stalkMap x).hom)
      (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) ?_)
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Ideal.quotientMap_mk]
    exact hψ s
  have hα : ∀ s, (φ0.comp ((U.T2.toBase κ.L').stalkMap x).hom)
      (U.firstOpen.V.presheaf.germ U0.1 ((U.T2.toBase κ.L').base x) hx s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU s := fun s => hval s
  have hφ1 : Spec.map (CommRingCat.ofHom φ0) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.T2.toBase κ.L' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.specMap_comp_fromSpecStalk_eq_of_pointHom U0 χ' j' hU _ hx _ hα
  obtain ⟨h0, hh⟩ := himg
  have hφM : Spec.map (CommRingCat.ofHom (e.comp φ0)) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    rw [← hh]
    have : CommRingCat.ofHom (e.comp φ0) = CommRingCat.ofHom φ0 ≫ CommRingCat.ofHom e := rfl
    rw [this, Spec.map_comp, Category.assoc]
    show Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom φ0) ≫
      (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.T2.toBase κ.L' ≫ U.firstOpenToBase = _
    rw [← hφ1]
    simp only [Category.assoc]
  have ht' : (e.comp φ0) ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) ≠ 0 := by
    rw [RingHom.comp_apply, ← hτ, hval]
    intro h1
    exact hτ0 ((map_eq_zero_iff _ (Ideal.quotEquivOfEq h).injective).1 h1)
  have hval2 : ∀ χ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}),
      (Spec.map (CommRingCat.ofHom χ0) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase).appTop Er.boundaryFunction =
        (Scheme.ΓSpecIso _).inv (χ0 ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction))) := by
    intro χ0
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.globalSections_specMap_comp_fromSpecStalk]
  have hEq : ψ ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) =
      (e.comp φ0) ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) := by
    have h2 := congrArg (fun f => f.appTop Er.boundaryFunction) (hψM.trans hφM.symm)
    simp only [hval2] at h2
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1 h2
  have ht : ψ ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction)) ≠ 0 := by
    rw [hEq]
    exact ht'
  have : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hj.2).2.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.stalkHom_eq_of_comp_openImmersion U.secondTowerToBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π) x ψ (e.comp φ0) (hψM.trans hφM.symm) _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.basicOpen_le_complement_support hb) ht ht'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness

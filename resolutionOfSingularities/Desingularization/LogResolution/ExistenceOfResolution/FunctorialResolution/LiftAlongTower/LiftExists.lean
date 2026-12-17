import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LinearTruncation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.MovedPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.SeparatedUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.TowerLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.StalkMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderTruncation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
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
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftExists
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_comp {D D' : Type u} [CommRing D] [CommRing D'] [IsLocalRing D] [IsLocalRing D'] (φ : D →+* D')
    [IsLocalHom φ] {X : Scheme.{u}} (f : Spec (CommRingCat.of D) ⟶ X) :
    (Spec.map (CommRingCat.ofHom φ) ≫ f).base (closedPoint D') = f.base (closedPoint D) := by
  show f.base ((Spec.map (CommRingCat.ofHom φ)).base (closedPoint D')) = _
  congr 1
  exact IsLocalRing.comap_closedPoint φ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_stalk_comp {D' : Type u} [CommRing D'] [IsLocalRing D'] {X Y : Scheme.{u}} (x : X)
    (φ : X.presheaf.stalk x →+* D') [IsLocalHom φ] (k : X ⟶ Y) :
    (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x ≫ k).base (closedPoint D') = k.base x := by
  show k.base ((X.fromSpecStalk x).base ((Spec.map (CommRingCat.ofHom φ)).base (closedPoint D'))) = _
  have : (Spec.map (CommRingCat.ofHom φ)).base (closedPoint D') = closedPoint (X.presheaf.stalk x) :=
    IsLocalRing.comap_closedPoint φ
  rw [this, Scheme.fromSpecStalk_closedPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.lift_exists_of (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.RescaledQuotientNormalLocal.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.CentreIdealsCartierAtMovedPoint.{u} p) (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.PointLiftExistence.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv O _ _ _ Vp hAC hSF χ' j' hch' himg1 hU hτ0 hτm
    φ0 hloc hval hI j Jg hj himg hG h
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation Tr κ Er U x U0 χ M AA gv τ Tl g hx O Vp χ' j' hU φ0 j Jg :=
    ⟨hH, hC, hx1, hx2, hD, hτ, hgv, hAC, hSF, hch', himg1, hτ0, hτm, hloc, hval, hI, hj, himg, hG, h⟩
  obtain ⟨hdom, hicl, hlr⟩ := hN Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨hK1, hK2⟩ := hK Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses hH
  obtain ⟨hR, -, -, he0, -, hπ0, -, -, -, hT1, hιo, hιD, -, -, hT2, -⟩ := hb
  have : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hj.2).2.1
  set e : (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    (Ideal.quotEquivOfEq h).toRingHom with he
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
  have hTP : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop Er.boundaryFunction ≠ 0 := by
    rw [← hφM, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.globalSections_specMap_comp_fromSpecStalk]
    intro h1
    exact ht' ((map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1).1 h1)
  have hTm : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N)).appTop Er.boundaryFunction ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint_app_top_ne_zero χ hG _ Er.boundaryFunction hTP
  have hl0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) ≫ inv U.e0) ≫ U.e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hg0 : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) ≫ inv U.e0).base z ∉
      U.X0.π.support := by
    intro z hz
    rw [hπ0, Scheme.IdealSheafData.support_comap] at hz
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.not_mem_support_of_basicOpen Er.boundaryFunction _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_mem_basicOpen _ Er.boundaryFunction hTm z)
    have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N)) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) ≫ inv U.e0) ≫ U.e0 := by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [e1, Scheme.Hom.comp_apply]
    exact hz
  obtain ⟨l1, hl1, hg1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_along_tower hR hT1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) _ hg0
    (fun i hi l hl => hK1 i hi l (by rw [← hl0, ← hl, Category.assoc])) κ.L le_rfl
  have hRl : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    IsLocalRing.of_surjective' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_surjective hG (j Tl ^ κ.N))
  have hredl : IsLocalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG (j Tl ^ κ.N)) := IsLocalHom.of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_surjective hG (j Tl ^ κ.N))
  have heφ : IsLocalHom (e.comp φ0) := by
    have : IsLocalHom e := ⟨fun a ha => by simpa [he] using ha.map (Ideal.quotEquivOfEq h).symm⟩
    infer_instance
  have : IsProper (U.T1.toBase κ.L) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map hR hT1 κ.L le_rfl
  have hsep1 : IsSeparated U.firstTowerToBase := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]; infer_instance
  have hoi1 : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T1.level κ.L).2.π).ι ≫ U.firstTowerToBase) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement hR hT1 U.e0 (by infer_instance) κ.L le_rfl
  have hπ1 : (U.T1.level κ.L).2.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, ← Scheme.IdealSheafData.comap_comp]
  have hm1 : l1 ≫ U.firstTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, ← Category.assoc, hl1, hl0]
  have heq1 : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG (j Tl ^ κ.N))) ≫ l1 =
      Spec.map (CommRingCat.ofHom (e.comp φ0)) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.T2.toBase κ.L' ≫ U.ι := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.eq_of_comp_separated U.firstTowerToBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T1.level κ.L).2.π) Er.boundaryFunction (by rw [hπ1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.basicOpen_le_complement_support _ _) _ _ ?_ ?_
    · rw [Category.assoc, hm1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint, ← hφM]
      simp only [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase]
    · rw [Category.assoc, hm1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint]; exact hTP
  have hc1 : l1.base (closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) ∈ U.ι.opensRange := by
    have e2 : l1.base (closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) = (U.T2.toBase κ.L' ≫ U.ι).base x :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG (j Tl ^ κ.N)) l1).symm.trans
        ((congrArg (fun f => f.base (closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) heq1).trans
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_stalk_comp x (e.comp φ0) (U.T2.toBase κ.L' ≫ U.ι)))
    rw [e2, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hr1 : Set.range l1.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.mem_of_closedPoint_mem l1 U.ι.opensRange hc1 z
  have hlV := IsOpenImmersion.lift_fac U.ι l1 hr1
  have hgV : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ IsOpenImmersion.lift U.ι l1 hr1).base z ∉
      U.firstOpen.π.support := by
    intro z hz
    rw [hιD.1.2.1, Scheme.IdealSheafData.support_comap] at hz
    apply hg1 z
    have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ l1 =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ≫ IsOpenImmersion.lift U.ι l1 hr1) ≫ U.ι := by
      rw [Category.assoc, hlV]
    rw [e3, Scheme.Hom.comp_apply]
    exact hz
  have hmV : IsOpenImmersion.lift U.ι l1 hr1 ≫ U.firstOpenToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, ← Category.assoc, hlV, hm1]
  obtain ⟨l2, hl2, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_along_tower hR hT2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) _ hgV
    (fun i hi l hl => hK2 i hi l (by rw [← hmV, ← hl, Category.assoc])) κ.L' le_rfl
  have hm2 : l2 ≫ U.secondTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, ← Category.assoc, hl2, hmV]
  have : IsProper (U.T2.toBase κ.L') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map hR hT2 κ.L' le_rfl
  have hsep2 : IsSeparated U.secondTowerToBase := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase]; infer_instance
  have hoi2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses hH)
  have heq2 : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG (j Tl ^ κ.N))) ≫ l2 =
      Spec.map (CommRingCat.ofHom (e.comp φ0)) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.eq_of_comp_separated U.secondTowerToBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π) Er.boundaryFunction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.basicOpen_le_complement_support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses hH)) _ _ ?_ ?_
    · rw [Category.assoc, hm2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint, ← hφM, Category.assoc]
    · rw [Category.assoc, hm2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint]; exact hTP
  have hcl : l2.base (closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) = x :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG (j Tl ^ κ.N)) l2).symm.trans
      ((congrArg (fun f => f.base (closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) heq2).trans
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.closedPoint_stalk_comp x (e.comp φ0) (𝟙 _)))
  obtain ⟨ψ, hψl, hψ⟩ : ∃ ψ : (U.T2.level κ.L').2.V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p),
      IsLocalHom ψ ∧ Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x = l2 := by
    have key : ∀ y (_ : l2.base (closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) = y),
        ∃ ψ : (U.T2.level κ.L').2.V.presheaf.stalk y →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p),
          IsLocalHom ψ ∧ Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk y = l2 := by
      intro y hy
      subst hy
      exact ⟨(Scheme.stalkClosedPointTo l2).hom, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk l2⟩
    exact key x hcl
  have hψm : Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
    rw [← Category.assoc, hψ, hm2]
  refine ⟨1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq hG (j Tl ^ κ.N) (j Tl ^ κ.N * 1) (mul_one _).symm).comp ψ, isUnit_one, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reduction_comp_toLinearTruncationOfEq]
    infer_instance
  · intro hc s
    have hrng : U.secondTowerToBase.base x ∈ Set.range χ.c.base := by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.image_top_eq_opensRange]
      exact hc
    obtain ⟨z', hz'⟩ := hrng
    have hspec : Spec.map (CommRingCat.ofHom (ψ.comp (U.secondTowerToBase.stalkMap x).hom)) ≫ Er.EE.fromSpecStalk (U.secondTowerToBase.base x) =
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg (j Tl ^ κ.N) (χ.C.equation p))) ≫ χ.c := by
      have e4 : CommRingCat.ofHom (ψ.comp (U.secondTowerToBase.stalkMap x).hom) = U.secondTowerToBase.stalkMap x ≫ CommRingCat.ofHom ψ := rfl
      rw [e4, Spec.map_comp (U.secondTowerToBase.stalkMap x) (CommRingCat.ofHom ψ), Category.assoc,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
      exact hψm
    have hg5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.germ_eq_of_specMap χ.c z' (U.secondTowerToBase.base x) hz' hc (ψ.comp (U.secondTowerToBase.stalkMap x).hom)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg (j Tl ^ κ.N) (χ.C.equation p)) hspec (Ideal.Quotient.mk _ s)
    have h5 : ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk U.secondTowerToBase x (χ.c ''ᵁ ⊤) hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.chartSectionMap χ s)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg (j Tl ^ κ.N) (χ.C.equation p) (Ideal.Quotient.mk _ s) := hg5
    rw [RingHom.comp_apply, h5, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_movedHom]
  · intro m hxm a hva
    obtain ⟨c, hcu, hca⟩ :=
      hCo Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL ψ hψl hψm m hxm a hva
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hca
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective d
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1 f * inl c, ?_, ?_⟩
    · rw [RingHom.comp_apply, ← hd, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_mk, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1).map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_C]
    · intro i hu
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul, snd_inl, fst_inl, Pi.zero_apply, mul_zero, zero_add, map_mul] at hu
      exact hcu (isUnit_of_mul_isUnit_left hu)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftExists

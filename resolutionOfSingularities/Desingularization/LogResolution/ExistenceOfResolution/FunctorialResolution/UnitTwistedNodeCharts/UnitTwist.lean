import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.TwistedFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusScheme
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitTwist
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) {F : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_app_top_of_isUnit {X Y : Scheme.{u}} (f : X ⟶ Y) {x : Γ(Y, ⊤)} (hx : IsUnit x) : IsUnit (f.appTop x) :=
  hx.map f.appTop.hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.pulledBackFibre E R e a ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift p R (pullback.fst _ _ ≫ b ≫ E.I.subschemeι ≫ e)
    ((pullback.fst (a ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop v *
      (pullback.snd (a ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R))
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_app_top_of_isUnit _ hv).mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_app_top_of_isUnit _ (Units.mkOfMulEqOne _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate_mul_inv p R)).isUnit))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.pulledBackFibre E R e a ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.pulledBackFibre E R e b :=
  pullback.lift (pullback.fst _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget E R e a b v hv) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift_projection p R _ _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_fst (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e a b v hv ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_snd (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e a b v hv ≫ pullback.snd _ _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget E R e a b v hv := pullback.lift_snd _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget_coord_eq (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget E R e a b v hv).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R) = (pullback.fst (a ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop v *
      (pullback.snd (a ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift_unitCoordinate p R _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget_comp_projection (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget E R e a b v hv ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R = pullback.fst _ _ ≫ b ≫ E.I.subschemeι ≫ e :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift_projection p R _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_unitTwist_inverse (a b : F ⟶ E.I.subscheme) (v w : Γ(F, ⊤)) (hv : IsUnit v) (hw : IsUnit w) (hvw : w * v = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e a b v hv ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e b a w hw = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_fst, Category.id_comp]
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_snd, Category.id_comp]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme_hom_ext
    · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget_comp_projection, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_fst, pullback.condition]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget_coord_eq, map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_snd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwistToChartTarget_coord_eq,
        ← mul_assoc, ← map_mul, hvw, map_one, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isIso_unitTwist (a b : F ⟶ E.I.subscheme) (v : Γ(F, ⊤)) (hv : IsUnit v) : IsIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e a b v hv) := by
  obtain ⟨w, hw⟩ : ∃ w, w * v = 1 := ⟨↑(hv.unit⁻¹), hv.val_inv_mul⟩
  have hw' : IsUnit w := (Units.mkOfMulEqOne _ _ hw).isUnit
  exact ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist E R e b a w hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_unitTwist_inverse E R e a b v w hv hw' hw,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitTwist_comp_unitTwist_inverse E R e b a w v hw' hv (by rw [mul_comm, hw])⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitTwist

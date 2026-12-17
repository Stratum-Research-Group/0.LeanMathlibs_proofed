import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.AffineQuasiProjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothPullbackSetups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusScheme
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.TwistedFibres
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient : Scheme.{u} := pullback e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e ⟶ E.EE := pullback.fst e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p (R + 1) := pullback.snd e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode p R

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instSmoothOfRelativeDimensionOneProjection : SmoothOfRelativeDimension 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (IsPullback.of_hasPullback e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).flip inferInstance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instSurjectiveProjection : Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) :=
  by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.surjective_unitLocusProjection p R; infer_instance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instQuasiCompactProjection : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) := by infer_instance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instIsSeparatedProjection : IsSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) := by infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isOpenImmersion_twistedChartMap [IsOpenImmersion e] : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap E R e) := inferInstance

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedUniformizer : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e, ⊤) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap E R e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 0)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistUnit : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e, ⊤) := (pullback.snd e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_twistUnit : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistUnit E R e) := by
  refine (Units.mkOfMulEqOne _ ((pullback.snd e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R)) ?_).isUnit
  rw [← map_mul, mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate_mul_inv, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection_uniformizer_eq (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e).appTop E.T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistUnit E R e * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedUniformizer E R e := by
  rw [← heT, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, pullback.condition, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedUniformizer, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode_coord_zero,
    map_mul, ← mul_assoc, ← map_mul, mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv p R), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate_mul_inv, map_one, one_mul]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instSmoothUnitLocusProjection : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R) := SmoothOfRelativeDimension.smooth 1 _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isSeparated_projection_comp : IsSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s) := by have := E.sep; infer_instance
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.locallyOfFiniteType_projection_comp : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s) := by have := E.lft; infer_instance
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.quasiCompact_projection_comp : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s) := by have := E.qc; infer_instance
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.flat_projection_comp : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s) := by have := E.flat; infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.smoothPullbackSetup E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedUniformizer E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistUnit E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_twistUnit E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection_uniformizer_eq E R e heT) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isSeparated_projection_comp E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.locallyOfFiniteType_projection_comp E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.quasiCompact_projection_comp E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.flat_projection_comp E R e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup_ambient (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup E R e heT).EE = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetupProjection (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup E R e heT).EE ⟶ E.EE := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isSetupHom_twistedSetupProjection (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup E R e heT) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetupProjection E R e heT) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isSetupHom_smoothPullbackSetup E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedAmbient E R e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) _ _ _ _ _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isFlatFF_twistedSetup (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup E R e heT) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isFlatFF_smoothPullbackSetup _ _ _ _ _ _ _ _ _ _ _ _ rfl hE

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isQuasiProjOver_twistedSetup (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) [IsOpenImmersion e] : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedSetup E R e heT).s := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_locallyOfFiniteType p (R + 1)
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_comp_of_isImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap E R e) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_of_isAffine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p (R + 1)))
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.hom_spec_localization_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e ≫ E.s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.twistedChartMap E R e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p (R + 1))]
  exact h

section

variable {F : Scheme.{u}}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.pulledBackFibre (c : F ⟶ E.I.subscheme) : Scheme.{u} := pullback (c ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback (c : F ⟶ E.I.subscheme) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.pulledBackFibre E R e c ⟶ pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) E.I.subschemeι :=
  pullback.lift (pullback.lift (pullback.fst _ _ ≫ c ≫ E.I.subschemeι) (pullback.snd _ _)
    (by simp [pullback.condition])) (pullback.fst _ _ ≫ c) ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback_fst (c : F ⟶ E.I.subscheme) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback E R e c ≫ pullback.fst _ _ =
    pullback.lift (pullback.fst _ _ ≫ c ≫ E.I.subschemeι) (pullback.snd _ _) (by simp [pullback.condition]) :=
  pullback.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback_snd (c : F ⟶ E.I.subscheme) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback E R e c ≫ pullback.snd _ _ = pullback.fst _ _ ≫ c :=
  pullback.lift_snd _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isPullback_fibreToPullback (c : F ⟶ E.I.subscheme) :
    IsPullback (pullback.fst (c ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback E R e c) c
      (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) E.I.subschemeι) := by
  have hA := IsPullback.of_hasPullback e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)
  have hB := IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) E.I.subschemeι
  have hPP := hB.flip.paste_vert hA
  refine IsPullback.of_bot ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback_snd E R e c).symm hPP
  have hF := IsPullback.of_hasPullback (c ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback E R e c ≫ pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.projection E R e) E.I.subschemeι ≫ pullback.snd e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R) =
      pullback.snd (c ≫ E.I.subschemeι ≫ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R) := by
    rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback_fst, pullback.lift_snd]
  rw [h1]
  exact hF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.etale_fibreToPullback (c : F ⟶ E.I.subscheme) (hc : Etale c) : Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.fibreToPullback E R e c) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isPullback_fibreToPullback E R e c) hc

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.TwistedFibres

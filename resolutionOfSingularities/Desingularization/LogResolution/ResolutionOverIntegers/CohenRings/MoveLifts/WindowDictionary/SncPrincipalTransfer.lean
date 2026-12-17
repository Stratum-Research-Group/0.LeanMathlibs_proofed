import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSncPrincipalIffOfMoveRefinement

def IsSncPrincipalOnModel {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (w : A.Point) : Prop :=
  ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup A.F I' w R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt A.boundaryIdeal R' ∧
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.space J') R'

def IsTiltCenter {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} (τ : TiltPoint Vp kb Kb) (R : Subalgebra kb Kb) : Prop :=
  R ≤ τ.R ∧ ∀ f ∈ R, τ.seminorm f ≤ 1 ∧ (τ.seminorm f < 1 ↔ ¬ IsUnitIn R f)

noncomputable def idealNorm {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} (W : PointSpace kb Kb) (J : IdealSheaf kb Kb)
    (τ : TiltPoint Vp kb Kb) : ℝ :=
  sSup {t | ∃ R ∈ W, IsTiltCenter τ R ∧ ∃ f ∈ J R, t = τ.seminorm f}

def IsSncPrincipalOnTilt {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} (Vb : PointSpace kb Kb) (πb Ib Jb : IdealSheaf kb Kb) (τ : TiltPoint Vp kb Kb) :
    Prop :=
  ∃ Rb ∈ normalizedBlowup Vb Ib, IsTiltCenter τ Rb ∧ IsSncAt (pullback Vb πb) Rb ∧ IsPrincipalAt (pullback Vb Jb) Rb

end TiltSncPrincipalIffOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeInterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def TorsorDescentHypotheses (r₀ : ℕ) (s₁ s' Jc : IdealSheaf k (T.Kf (i+1))) (Vt V' : PointSpace k (T.Kf (i+1)))
    (K₀ N₀ : Set (LocalSeminorm k (T.Kf (i+1)))) : Prop :=
  (0 < r₀ ∧ RadiusExponentDominatesDimAddPDegree p (T.X' (i+1)).F 2 r₀) ∧
  IsStableOnCube V tt B T (i+1) s₁ ∧ IsStableOnCube V tt B T (i+1) s' ∧
  IsOpenSubspace Vt (normalizedBlowup (T.X' (i+1)).F.X s₁) ∧ StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) Vt ∧
  IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') ∧ StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V' ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver V' Vt ∧
  (∀ R ∈ V', IsPrincipalAt (pullback (T.X' (i+1)).F.X s₁) R) ∧
  IsInvertibleMonomialIdeal (T.X' (i+1)).F V' Jc ∧
  (∀ P ∈ boundaryPoints (Vp := V) (t := tt) (T.X' (i+1)).F V', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt V tt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt V' P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P)) ∧
  @IsCompact _ (T.X' (i+1)).F.topology K₀ ∧ @IsOpen _ (T.X' (i+1)).F.topology N₀ ∧ K₀ ⊆ N₀ ∧
  N₀ ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube V' ∧
  (∀ w ∈ N₀ ∩ (T.X' (i+1)).F.normSphere, Real.exp (-1) < idealNorm V' Jc w ^ (2 * r₀))

structure RadiusTorsorFrame (r₀ : ℕ) where
  K₂ : Type u
  [instField : Field K₂]
  [instAlgebraBaseRing : Algebra k K₂]
  [instAlgebraFunctionField : Algebra K K₂]
  [instAlgebraCubeField : Algebra (T.Kf (i+2)) K₂]
  [towB : IsScalarTower k K K₂]
  [towc : IsScalarTower k (T.Kf (i+2)) K₂]
  [towBc : IsScalarTower K (T.Kf (i+2)) K₂]
  X2 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F (i+3) K₂
  Tt : K₂
  rad : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsRadiusTorsorVariable (T.X' (i+2)).F X2.F Tt r₀
  v_last : X2.v (Fin.last (i+2)) = Tt
  v_cast : ∀ l : Fin (i+2), X2.v l.castSucc = algebraMap (T.Kf (i+2)) K₂ ((T.X' (i+2)).v l)

attribute [instance] RadiusTorsorFrame.instField RadiusTorsorFrame.instAlgebraBaseRing RadiusTorsorFrame.instAlgebraFunctionField RadiusTorsorFrame.instAlgebraCubeField RadiusTorsorFrame.towB RadiusTorsorFrame.towc RadiusTorsorFrame.towBc

variable {T i} {r₀ : ℕ} (D : RadiusTorsorFrame T i r₀)

def openMoves : UntiltPointRel V k D.K₂ tt := StablePrincipalization.openMove V tt (some B.N) D.X2

def IsEquivariant : PointSpace k D.K₂ → Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tt (some B.N) D.X2

def IsStable : PointSpace k D.K₂ → IdealSheaf k D.K₂ → Prop := fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V tt (some B.N) D.X2 W W J

def pullFromCube (J : IdealSheaf k (T.Kf (i+2))) : IdealSheaf k D.K₂ := pullToExtension (T.X' (i+2)).F.X J

abbrev boundaryIdeal : IdealSheaf k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F

def cubeVariableIdeal : IdealSheaf k D.K₂ := pullback D.X2.F.X (pullFromCube D (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)))

def psiNumerator : IdealSheaf k D.K₂ := idealMul (idealPow (cubeVariableIdeal D) 16) (idealPow (boundaryIdeal D) 4)
def psiDenominator : IdealSheaf k D.K₂ := idealAdd (idealPow (cubeVariableIdeal D) 32) (idealPow (boundaryIdeal D) 16)

def cubeVariableNormLeLocus (Y : PointSpace k D.K₂) (a : ℕ) : PointSpace k D.K₂ := {R | R ∈ Y ∧ idealPow (cubeVariableIdeal D) 16 R ⊆ idealPow (boundaryIdeal D) a R}
def cubeVariableNormGeLocus (Y : PointSpace k D.K₂) (a : ℕ) : PointSpace k D.K₂ := {R | R ∈ Y ∧ idealPow (boundaryIdeal D) a R ⊆ idealPow (cubeVariableIdeal D) 16 R}

def restrictionHom : T.Kf (i+1) →ₐ[k] D.K₂ :=
  (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂).comp (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2)))

def levelUntiltPoints (Y : PointSpace k D.K₂) (V'' : PointSpace k (T.Kf (i+1))) : Set (UntiltPoint V k D.K₂ tt) :=
  {P | P ∈ boundaryPoints D.X2.F Y ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P = Real.exp (-1) ∧ ∃ P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tt) (T.X' (i+1)).F V'', OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) P P₁}

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution

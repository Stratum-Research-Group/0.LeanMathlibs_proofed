import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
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
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def baseEmbedding : (i : ℕ) → T.Kf 0 →ₐ[Λ] T.Kf i
  | 0 => AlgHom.id Λ (T.Kf 0)
  | i + 1 => (IsScalarTower.toAlgHom Λ (T.Kf i) (T.Kf (i+1))).comp (baseEmbedding i)

def RestrictionPreservesBalls (i : ℕ) : Prop :=
  ∀ (Ψ : IdealSheaf Λ (T.Kf 0)) (mm : IdealSheaf Λ (T.Kf (i+1))) (Vt : PointSpace Λ (T.Kf (i+1))),
    IsStableOnCube V t B T 0 Ψ → (∀ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ), IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) mm R) →
    IsOpenSubspace Vt (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm) →
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt →
    ∀ P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F Vt, ∀ (Q : UntiltPoint V Λ (T.Kf (i+1)) t) (r : NNReal), r ≤ 1 →
      InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) (U := Vt) (AlgHom.id Λ (T.Kf (i+1))) P₁ Q r true →
      ∃ P₀ Q₀ : UntiltPoint V Λ (T.Kf 0) t, OrderReductionOnBalls.UntiltRestrictsTo (baseEmbedding T (i+1)) P₁ P₀ ∧ OrderReductionOnBalls.UntiltRestrictsTo (baseEmbedding T (i+1)) Q Q₀ ∧
        InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) (U := normalizedBlowup (T.X' 0).F.X Ψ) (AlgHom.id Λ (T.Kf 0)) P₀ Q₀ r true

def StableIdealGeneratedByMonomialQuotients (i : ℕ) : Prop :=
  ∀ (s' : IdealSheaf Λ (T.Kf (i+1))) (Vt : PointSpace Λ (T.Kf (i+1))) (A : Subalgebra Λ (T.Kf 0)),
    IsStableOnCube V t B T (i+1) s' → StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ (T.X' 0).F.X →
    ∀ P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F Vt, ∀ P₀ : UntiltPoint V Λ (T.Kf 0) t, OrderReductionOnBalls.UntiltRestrictsTo (baseEmbedding T (i+1)) P₁ P₀ →
    (∃ R₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, IsCenter P₀ R₀) → ∀ R ∈ Vt, IsCenter P₁ R →
    ∃ S : Set (T.Kf (i+1)), S ⊆ (R : Set (T.Kf (i+1))) ∧ pullback (T.X' (i+1)).F.X s' R = spanIn R S ∧
      ∀ s ∈ S, ∃ h ∈ A, h ≠ 0 ∧ ∃ m₁ ∈ boundaryMonoid (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) R, ∃ m₂ ∈ boundaryMonoid (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) R,
        s * m₂ = baseEmbedding T (i+1) h * m₁

def GaussPointCommutesWithRestriction (i : ℕ) : Prop :=
  ∀ u ∈ (T.X' (i+1)).F.normSphere,
    StablePrincipalization.restrictToBase T (i+1) (gaussPoint V t B.N (T.X' (i+1)) u) = gaussPoint V t B.N (T.X' 0) (StablePrincipalization.restrictToBase T (i+1) u)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianConstancyInputsOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      ∀ i, RestrictionPreservesBalls V t T i ∧ StableIdealGeneratedByMonomialQuotients V t T i ∧ GaussPointCommutesWithRestriction V t T i ∧ OrderReductionOnBalls.UnitBallEqChartBallOne V t (T.X' i).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

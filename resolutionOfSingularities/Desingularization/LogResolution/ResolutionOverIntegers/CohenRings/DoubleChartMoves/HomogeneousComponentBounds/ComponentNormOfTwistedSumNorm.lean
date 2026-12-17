import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.ComponentNormOfBoundExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.ComponentBoundValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.UntiltPointOver
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem homogeneousComponentNormLe_of_twistedSumNormLe (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (hST : ComponentNormLeOfTwistedSumBound Vp)
    (hTw : TwistedSumNormLeIdealNorm eqv yy) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal.HomogeneousComponentNormLe eqv yy := by
  intro hstd
  obtain ⟨e₀, s₀, φ₀, hW⟩ := hstd.1
  have hVR := componentBoundExtendsFromTopPoints_of_valuativeCriterion Λ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hW)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hW)
  exact homogeneousComponentNormLe_of_componentBoundExtends eqv yy hVR (existsUntiltPointOver eqv yy) hST hTw hstd

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

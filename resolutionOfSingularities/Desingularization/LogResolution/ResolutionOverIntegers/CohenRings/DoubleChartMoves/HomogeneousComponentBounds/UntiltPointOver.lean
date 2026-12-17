import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedComponentNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem existsUntiltPointOver (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : ExistsUntiltPointOver eqv yy := by
  intro hstd Ach w _ hAX _ hwt
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -, -, -, hF1, -, hAC, -⟩ := hstd
  obtain ⟨hwX, hπ, R, ⟨hR, hZ⟩, hcw⟩ := hwt
  obtain ⟨D, hD, hRSubset⟩ := yy.tiltData.T.cov R (hAX hR) hZ
  exact NormFunctionTransfer.exists_untiltPoint_liesOver_of_mem_boundaryTube Vp yy.tiltData.T hW hAC hF1 (seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p kb red s₀ t φ₀ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) hD ⟨hwX, hπ, R, ⟨hRSubset, hZ⟩, hcw⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

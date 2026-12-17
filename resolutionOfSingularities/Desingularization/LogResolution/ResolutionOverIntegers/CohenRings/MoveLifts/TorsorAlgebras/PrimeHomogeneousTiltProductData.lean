import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonomialPullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousChartCover
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsTiltProductDataPrimeHomogeneous (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] : Prop :=
  FrameOfHomogeneousOpen Λ → OpenModelHasQuasiProjectiveSections Λ →
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {e : ℕ} (s : Fin e → Λ) (φ : Λ →+* Λ)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ), ExistsTiltWithProductStructure Vp Λ hB →
  ∀ {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ),
    F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → WindowHypotheses (p := p) F eqv V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V →
    ∃ FV : EquivariantBoundaryVariety Λ KV j, FV.X = V ∧ FV.G = F.G ∧ FV.π = pullback F.X F.π ∧ FV.p = F.p ∧
      ∃ TD : TiltProductData Vp Λ kb red KV t j FV, BoundaryComponentsPrime TD ∧ HasHomogeneousChartPairs TD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

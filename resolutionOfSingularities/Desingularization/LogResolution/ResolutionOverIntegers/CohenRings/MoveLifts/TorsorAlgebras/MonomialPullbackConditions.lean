import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def BoundaryComponentsPrime {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
    {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj}
    (TD : TiltProductData Vp Λ kb red K t jj F) : Prop :=
  ∀ i (a : TD.AA) (b : TD.AAb), (a : TD.Kh) = TD.coord i → (b : TD.Kb) = TD.tiltCoord i →
    (Ideal.span {a} : Ideal TD.AA).IsPrime ∧ (Ideal.span {b} : Ideal TD.AAb).IsPrime

def InvertibleMonomialPullbackIsMonomial (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] :
    Prop :=
  ExistsGradedStrictChartOfNatCastNeZero Λ →
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV),
    ExistsWittBase p red t → F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → WindowHypotheses (p := p) F eqv V Tv r₀ →
    FV.X = V → FV.G = F.G → FV.π = pullback F.X F.π → FV.p = F.p → BoundaryComponentsPrime TD →
    ∀ aa : IdealSheaf Λ KV, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∃ b : Fin TD.r → ℕ, ∀ R ∈ TD.T.F.X, ∀ R₀ ∈ FV.X,
      (∀ x ∈ R₀, TD.ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, TD.ι x ∈ nonUnitsIn R) → ∀ m, aa R₀ = spanIn R₀ {m} →
      ∃ u : TD.Kh, IsUnitIn R u ∧ TD.ι m = u * ∏ i, TD.coord i ^ b i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

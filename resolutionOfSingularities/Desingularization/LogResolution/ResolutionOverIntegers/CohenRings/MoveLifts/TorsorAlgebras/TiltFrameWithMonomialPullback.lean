import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltFrameWithMonomialPullback (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
    (red : Λ →+* kb) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t)
    extends TiltFrame Vp Λ kb red F V Tv r₀ om where
  monoPull : ∀ aa : IdealSheaf Λ KV, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∃ b : Fin tiltData.r → ℕ, ∀ R ∈ tiltData.T.F.X, ∀ R₀ ∈ FV.X,
    (∀ x ∈ R₀, tiltData.ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, tiltData.ι x ∈ nonUnitsIn R) → ∀ m, aa R₀ = spanIn R₀ {m} →
    ∃ u : tiltData.Kh, IsUnitIn R u ∧ tiltData.ι m = u * ∏ i, tiltData.coord i ^ b i

def ExistsTiltFrameWithMonomialPullbackOverBase (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] (F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ N : ℕ),
    HasWittBaseOver p red t → WindowPremises Λ p kb t F₀ (some N) Vp → BoundaryContainsParameters X'.F t → TubeCoveredByUntiltPoints Vp t X'.F → MonicPolynomialsHaveRoots Vp →
    WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t (some N) X' V) V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected X'.F V →
    Nonempty (TiltFrameWithMonomialPullback Vp Λ kb red X'.F V Tv r₀ (fun P Q : UntiltPoint Vp Λ KV t => IsMove (some N) X' P Q true))

def ExistsTiltFrameWithMonomialPullbackTrivialMoves (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ),
    HasWittBaseOver p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.WindowPremises kb t Vp F →
    WindowHypotheses (p := p) F (fun _ => True) V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V →
    Nonempty (TiltFrameWithMonomialPullback Vp Λ kb red F V Tv r₀ (fun _ _ : UntiltPoint Vp Λ KV t => False))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

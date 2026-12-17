import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryInputTrivialMoves
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

def ExistsDeltaAtBoundaryPoints (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] : Prop :=
  ∀ (red : Λ →+* κ) {m : ℕ} (t : Fin m → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ),
    HasWittBaseOver p red t → F.p = p → BoundaryContainsParameters F t → WindowHypotheses (p := p) F (fun _ => True) V Tv r₀ →
    ∀ R ∈ V, (1 : KV) ∉ pullback F.X F.π R → ∃ δ : ℕ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

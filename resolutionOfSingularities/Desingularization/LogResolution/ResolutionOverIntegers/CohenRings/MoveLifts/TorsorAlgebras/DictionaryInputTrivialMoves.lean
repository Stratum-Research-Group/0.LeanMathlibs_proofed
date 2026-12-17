import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameWithMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonomialPullbackConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsDictionaryInputTrivialMoves (Vp : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ] :
    Prop :=
  ∀ (red : Λ →+* κ) {m : ℕ} (t : Fin m → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ),
    HasWittBaseOver p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.WindowPremises κ t Vp F →
    WindowHypotheses (p := p) F (fun _ => True) V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V →
    ∃ I : CorrespondenceData Vp Λ κ red F V Tv r₀ (fun _ _ : UntiltPoint Vp Λ KV t => False), BoundaryComponentsPrime I.tiltData

def ExistsDictionaryOfTrivialMoveInput (Vp : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ] :
    Prop :=
  ∀ (red : Λ →+* κ) {m : ℕ} (t : Fin m → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ)
    (I : CorrespondenceData Vp Λ κ red F V Tv r₀ (fun _ _ : UntiltPoint Vp Λ KV t => False)),
    HasWittBaseOver p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.WindowPremises κ t Vp F →
    WindowHypotheses (p := p) F (fun _ => True) V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V → 2 ≤ r₀ →
    ∃ dict : MoveDictionary (SpacePoint Vp Λ t F V) (TubeTiltPoint Vp I.A), dict.lies = I.LiesOver ∧
      (∀ P P', dict.tball P P' ↔ InUntiltNormBall Vp F V Tv P P') ∧ (∀ P P', dict.om P P' ↔ False) ∧
      dict.omY = I.OpenMove ∧ dict.torY = I.TorusMove ∧
      ∀ ζ ζ' P i, dict.lies ζ P → dict.lies ζ' P → SameReductionOn Vp (I.D.A i) ζ.1 ζ'.1 →
        Relation.ReflTransGen (fun y y' => dict.omY y y' ∨ dict.torY y y') ζ ζ'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

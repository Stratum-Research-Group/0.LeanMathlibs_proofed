import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation MonicPolynomialsHaveRoots)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
def ExistsDictRelOfLocalRing (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t)
    (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om), HasWittBaseOver p red t → MonicPolynomialsHaveRoots Vp → 2 ≤ r₀ → MoveRelRealizedByTorusSteps I →
    ∃ dict : MoveDictionary (SpacePoint Vp Λ t F V) (TubeTiltPoint Vp I.A), dict.lies = I.LiesOver ∧
      (∀ P P', dict.tball P P' ↔ InUntiltNormBall Vp F V Tv P P') ∧ (∀ P P', dict.om P P' ↔ om P.1 P'.1) ∧
      dict.omY = I.OpenMove ∧ dict.torY = I.TorusMove ∧
      ∀ ζ ζ' P i, dict.lies ζ P → dict.lies ζ' P → SameReductionOn Vp (I.D.A i) ζ.1 ζ'.1 →
        Relation.ReflTransGen (fun y y' => dict.omY y y' ∨ dict.torY y y') ζ ζ'
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

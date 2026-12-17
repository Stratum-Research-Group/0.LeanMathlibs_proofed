import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableNormAlongMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def StableNormLeAlongMove : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable J' → ∀ (z z' : TubeTiltPoint Vp yy.A) (w w' : yy.A.Point),
    (yy.dict.omY z z' ∨ yy.dict.torY z z') → LiesOverSeminormPoint z.1 w → LiesOverSeminormPoint z'.1 w' → yy.A.idealNorm J' w' ≤ yy.A.idealNorm J' w

def MovesSymmetric : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ z z' : TubeTiltPoint Vp yy.A, (yy.dict.omY z z' ∨ yy.dict.torY z z') → (yy.dict.omY z' z ∨ yy.dict.torY z' z)

theorem forall_tiltCondition_of_le_of_symm (hle : StableNormLeAlongMove.{u}) (hs : MovesSymmetric.{u}) : StableNormConstAlongMoves.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J' hJ' z z' w w' hzz hw hw'
  exact le_antisymm (hle p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy J' hJ' z z' w w' hzz hw hw')
    (hle p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy J' hJ' z' z w' w
      (hs p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy z z' hzz) hw' hw)

theorem tiltLocalCondition_of_forall (h : StableNormConstAlongMoves.{u}) (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : TiltIdealCorrespondence.StableNormConstAlongMovesAt p Λ kb :=
  fun O _ _ _ Vp red _ t KV _ _ _ _ F eqv V Tv r₀ om => h p O Vp Λ kb red t KV F eqv V Tv r₀ om om

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

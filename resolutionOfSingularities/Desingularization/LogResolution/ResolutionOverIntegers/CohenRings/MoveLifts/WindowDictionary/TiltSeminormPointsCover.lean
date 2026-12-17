import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltStandingHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

def BoundaryNormEqOfLiesOver : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm yy.A.F.π ζ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P

def ModelIsSnc : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ R ∈ yy.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R

end TiltSeminormPointsCoverOfMoveRefinement

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement in
theorem tiltSeminormPointsCoverOfMoveRefinement_of_modelIsSnc (hpi : BoundaryNormEqOfLiesOver.{u}) (hsnc : ModelIsSnc.{u}) : TiltSeminormPointsCoverOfMoveRefinement.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy
  refine ⟨?_, ?_, hsnc p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy⟩
  · intro P hP
    obtain ⟨z, hz⟩ := yy.dict.ex_over ⟨P, hP⟩
    obtain ⟨w, hw, hzw⟩ := z.2
    obtain ⟨h1, h2, R, hR, hc⟩ := hw
    exact ⟨w, ⟨h1, h2, R, hR.1, hc⟩, hP, z, hzw, hz⟩
  · intro ζ P h
    exact ⟨h.1, h.2.1, hpi p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy ζ P h⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

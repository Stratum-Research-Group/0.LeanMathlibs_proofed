import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncModelOnBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

def BoundaryNormEqMonomialOnModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ (z : TubeTiltPoint Vp yy.A) (ζ : yy.A.Point) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τP → yy.A.idealNorm yy.A.F.π ζ = τP.seminorm (∏ i, yy.tiltData.tiltCoord i ^ yy.tiltData.α i)

def BoundaryNormEqMonomialOnUntilt : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V, ∀ (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb)
    (jl : D.S →+* WittVector p O), UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → D ∈ yy.tiltData.T.ch → D.IsChartLift Vp P' jl →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P = P'.seminorm (∏ i, yy.tiltData.coord i ^ yy.tiltData.α i)

def MonomialSeminormEqOfCorrespondence : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (K : Type u) [Field K] [Algebra Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj), UntiltFieldIsValued Vp →
  ∀ (TD : TiltProductData Vp Λ kb red K t jj F), ∀ D ∈ TD.T.ch, ∀ (P' : UntiltPoint Vp Λ TD.Kh t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb),
    D.Corresponds Vp P' τP → P'.seminorm (∏ i, TD.coord i ^ TD.α i) = τP.seminorm (∏ i, TD.tiltCoord i ^ TD.α i)

theorem boundaryNormEqOfLiesOver_of_monomial (h1 : BoundaryNormEqMonomialOnModel.{u}) (h2 : BoundaryNormEqMonomialOnUntilt.{u}) (h3 : MonomialSeminormEqOfCorrespondence.{u}) : BoundaryNormEqOfLiesOver.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy ζ P hl
  obtain ⟨hζ, hP, z, hzw, hzl⟩ := hl
  obtain ⟨P', τP, hPr, hτr, D, hD, hcorr⟩ := (yy.lies_eq z ⟨P, hP⟩).1 hzl
  obtain ⟨jl, τ, hj, hτ, hc⟩ := hcorr
  rw [h1 p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy z ζ τP hζ hzw hτr,
    h2 p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy P hP P' D jl hPr hD hj,
    h3 p O Vp Λ kb red t KV j yy.FV hstd.2.2.1.1 yy.tiltData D hD P' τP ⟨jl, τ, hj, hτ, hc⟩]

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltStandingHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def TiltGaussPointNormLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space JG → yy.A.F.G.IsHomogeneousIdeal yy.A.space JG →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space JG yy.A.boundaryIdeal → ∀ (TTT : Set (UntiltPoint Vp Λ KV t)) (f : UntiltPoint Vp Λ KV t → ℝ), TTT ⊆ boundaryPoints F V →
    (∀ P ∈ TTT, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsMonomialRadiusMove F om V Tv P Q → Q ∈ TTT ∧ f Q = f P) →
    (∀ ζ P, P ∈ TTT → SeminormPointLiesOver yy ζ P → yy.A.idealNorm JG ζ = f P) →
    ∀ ζ P, P ∈ TTT → SeminormPointLiesOver yy ζ P → ∃ η, yy.A.c.IsGaussPoint ζ η ∧ yy.A.idealNorm JG η ≤ yy.A.idealNorm JG ζ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

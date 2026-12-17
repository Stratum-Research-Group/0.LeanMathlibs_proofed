import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallConstantIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

def ExistsRadiusElementBoundingPowers (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∃ (Th : yy.tiltData.Kh),
    (∀ D ∈ yy.tiltData.T.ch, ∃ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback yy.FV.X yy.FV.π) yy.FV.X)
      (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
      IsHomogeneousZariskiChart yy.FV zc ∧ IsProductDoubleChartOver yy.FV yy.tiltData.T.F.G yy.tiltData.ι yy.tiltData.coord D zc ∧ 1 ≤ r₀ ∧
      (Nontrivial D.S → 4 * zc.n + 1 ≤ r₀) ∧
      (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧ (∀ l, D.C.α l = r₀ * γ l) ∧
      ∃ u : D.R, IsUnit u ∧ Th = (u : yy.tiltData.Kh) * ∏ l, ((x l : D.R) : yy.tiltData.Kh) ^ γ l) ∧
    ∀ (I : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → ∀ D : ℕ, 1 ≤ D →
      yy.tiltData.T.IdealNormLocallyConstantOfCompletedRadius yy.tiltData.ι Th yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D)

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

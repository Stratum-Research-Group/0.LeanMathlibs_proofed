import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProjectionOfNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

namespace ProductChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

def NormalizedBlowupChartProductChartComm (kb : Type u) [Field kb] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ} (ι : Kb →ₐ[kb] K) (β : Fin N → K),
    AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin kb (Set.range ι ∪ Set.range β) = ⊤ →
    ∀ (A : Subalgebra kb Kb) (h : K) (S : Set Kb) (s : Kb), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    h ∈ Algebra.adjoin kb ((ι '' (A : Set Kb)) ∪ Set.range β) → h ≠ 0 →
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.normalizedBlowupChart (productChart ι β A h) (ι '' S) (ι s) = productChart ι β (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s) h

def CenterOnProductBlowupContractsToBlowup (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    ∀ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' → R'.comap yy.ib ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib ∧
      ∃ (Ab : Subalgebra kb yy.tiltData.Kb) (h : yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab ∧ (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ Ab ∧
        h ∈ Algebra.adjoin kb ((yy.ib '' (Ab : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧ h ≠ 0 ∧
        R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β Ab h)

def CenterOnBlowupLiftsToProductBlowup (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    ∀ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb → ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ R'.comap yy.ib = Rb

theorem normalizedBlowupCommutesWithProjection_of_centers (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (ha : CenterOnProductBlowupContractsToBlowup kb) (hb : CenterOnBlowupLiftsToProductBlowup kb) : ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hS yy Ib hI hC ζ z τ hζ hz hτ
  exact ⟨ha p O Vp Λ red t KV F eqv V Tv r₀ om hS yy Ib hI hC ζ z τ hζ hz hτ,
    hb p O Vp Λ red t KV F eqv V Tv r₀ om hS yy Ib hI hC ζ z τ hζ hz hτ⟩

end ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

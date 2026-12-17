import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltIdealNormExtendedIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

theorem exists_isCenter_of_mem_normalizedBlowup {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
    {W : PointSpace k K} {I : IdealSheaf k K} {Q : UntiltPoint Vp k K t} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W I) (hc : IsCenter Q R) :
    ∃ R₀ ∈ W, IsCenter Q R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, d⟩ := hR
  exact ⟨R₀, hR₀, LiftNormAndSncPrincipalTransfer.isCenter_of_dominates hc d⟩

theorem exists_isCenter_of_inUnitBall {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
    {π : IdealSheaf k K} {W : PointSpace k K} {I : IdealSheaf k K} {P Q : UntiltPoint Vp k K t} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall π (normalizedBlowup W I) P Q) :
    ∃ R₀ ∈ W, IsCenter Q R₀ := by
  obtain ⟨R, hR, hs, -⟩ := h
  exact exists_isCenter_of_mem_normalizedBlowup hR hs.2.1

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem untiltIdealNorm_liftIdeal_eq (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {J : IdealSheaf Λ KV} (hJ : IsMonomialRadiusStable F om V Tv V J) {Q : UntiltPoint Vp Λ KV t} {Q' : UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q) (hQ : ∃ R ∈ V, IsCenter Q R) (hQ' : ∃ R ∈ yy.tiltData.T.F.X, IsCenter Q' R) :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) Q' = untiltIdealNorm V J Q := by
  obtain ⟨-, -, -, -, -, -, -, hW, -⟩ := hstd
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := hW
  have hsep : ∀ R ∈ V, ∀ R' ∈ V, ∀ Ov : Subalgebra Λ KV, (∀ x : KV, x ∈ Ov ∨ x⁻¹ ∈ Ov) → Dominates Ov R →
      Dominates Ov R' → R = R' := fun R hR R' hR' => modelsSeparated Λ KV j F W hWm R (hVW.1 hR) R' (hVW.1 hR')
  have hspan : ∀ R ∈ V, ∃ S : Set KV, S ⊆ R ∧ J R = spanIn R S := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
    obtain ⟨S, -, hSA, -, hJ'⟩ := hJ.1 A hA hAV
    refine ⟨S, ?_, hJ' R hRA⟩
    obtain ⟨q, -, hq⟩ := hRA
    intro s hs
    rw [hq]
    exact Algebra.subset_adjoin (Or.inl (hSA hs))
  have hdown := yy.tiltData.clauses.2.2.2.1
  rw [yy.FV_X] at hdown
  exact LiftNormAndSncPrincipalTransfer.untiltIdealNorm_extendIdealSheaf_eq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) yy.tiltData.ι V _ J hsep hspan hdown Q Q' hr hQ hQ'

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupNoetherianConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem spanIn_spanIn {K : Type u} [Field K] [Algebra Λ K] (R : Subalgebra Λ K) (S : Set K) :
    spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  simp

theorem isStrictNormalCrossingsPrincipal_iff_and_isPrincipalAt_iff (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CenterOnLiftedBlowupIsPolynomialLocalization yy) (hPU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackExtendsToLiftedBlowup yy) (hNL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IsNoetherianLocalOnHomogeneousBlowups F V)
    (hSnc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IsSncAtIffAlongPolynomialLocalization.{u}) (hPr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IsPrincipalIffAlongPolynomialLocalization.{u})
    {I J : IdealSheaf Λ KV} (hI : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V I) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V J)
    {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hP' : P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    ∀ R ∈ normalizedBlowup V I, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal yy I), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R' →
      (IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ↔ IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R') ∧
      (IsPrincipalAt (pullback V J) R ↔ IsPrincipalAt (pullback yy.tiltData.T.F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal yy J)) R') := by
  intro R hR hc R' hR' hc'
  obtain ⟨hcom, N, z, Q, hind, hQ, hR'eq⟩ := hS I hI P P' hP hr hP' R hR hc R' hR' hc'
  obtain ⟨hπ, hJ', hπR, hJR⟩ := hPU I J hI hJ R hR R' hR' hcom
  obtain ⟨hnoe, hloc⟩ := hNL I hI.1 hI.2.1 R hR
  have hπs : pullback F.X F.π R = spanIn R (pullback F.X F.π R) := by
    unfold pullback; rw [spanIn_spanIn]
  have hsnc := hSnc Λ KV yy.tiltData.Kh yy.tiltData.ι R R' z Q (pullback F.X F.π) (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) hnoe hloc hind hQ
    hR'eq hcom hπR hπs hπ
  have hp1 := hPr Λ KV yy.tiltData.Kh yy.tiltData.ι R R' z Q (pullback F.X F.π R) hnoe hloc hind hQ hR'eq hcom hπR
  have hp2 := hPr Λ KV yy.tiltData.Kh yy.tiltData.ι R R' z Q (pullback V J R) hnoe hloc hind hQ hR'eq hcom hJR
  have hJs : pullback V J R = spanIn R (pullback V J R) := by
    unfold pullback; rw [spanIn_spanIn]
  refine ⟨?_, ?_⟩
  · unfold IsStrictNormalCrossingsPrincipal
    rw [← hπs, ← hπ] at hp1
    exact and_congr hsnc hp1
  · unfold IsPrincipalAt
    rw [← hJs, ← hJ'] at hp2
    exact hp2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SncPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CenterEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominationAndHull
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonnegOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace UnitBallUnderBlowup
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}
  {nb : ℕ} {tb : Fin nb → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallUnderBlowup.mem_boundaryMonoid_pullback_of_dominates (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) (π : IdealSheaf Λ K) {R'' R' R0 : Subalgebra Λ K}
    (hL : IsLocalSubalgebra R'') (hd : Dominates R'' R') (hR0 : R0 ∈ X) (hd0 : Dominates R' R0) {m : K}
    (hm : m ∈ boundaryMonoid (pullback X π) R') : m ∈ boundaryMonoid (pullback X π) R'' := by
  obtain ⟨hmR, hm0, hsub⟩ := hm
  refine ⟨hd.1 hmR, hm0, ?_⟩
  have hsub' : {f | ∃ R ∈ X, Dominates R'' R ∧ f ∈ π R} ⊆ radicalIn R'' {((⟨m, hd.1 hmR⟩ : R'') : K)} := by
    rintro f ⟨R, hR, hdR, hf⟩
    have e : R = R0 := hV.dom_eq hX hR hR0 hL hdR (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hd0)
    subst e
    have hf' : f ∈ pullback X π R' := by
      show f ∈ spanIn R' {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R}
      unfold spanIn
      exact Submodule.subset_span ⟨R, hR, hd0, hf⟩
    obtain ⟨hfR, n, hn⟩ := hsub hf'
    exact ⟨hd.1 hfR, n, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.spanIn_subset_spanIn_of_le hd.1 _ hn⟩
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.spanIn_subset_radicalIn_singleton (⟨m, hd.1 hmR⟩ : R'') hsub'
  show spanIn R'' {f | ∃ R ∈ X, Dominates R'' R ∧ f ∈ π R} ⊆ radicalIn R'' {m}
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallUnderBlowup.sameGeometricCenter_of_dominates {P Q : UntiltPoint Vp Λ K tb} {R'' R' : Subalgebra Λ K} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R'')
    (hd : Dominates R'' R') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R' :=
  ⟨PointShadow.isCenter_of_dominates h.1 hd, PointShadow.isCenter_of_dominates h.2.1 hd, fun f hP hQ hf a ha => h.2.2 f hP hQ (hd.1 hf) a ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallUnderBlowup.inUnitBall_pullback_of_inIntrinsicUnitBall (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) (π : IdealSheaf Λ K) {B : PointSpace Λ K}
    {P Q : UntiltPoint Vp Λ K tb} {R'' R' R0 : Subalgebra Λ K} (hL : IsLocalSubalgebra R'') (hd : Dominates R'' R') (hR' : R' ∈ B)
    (hR0 : R0 ∈ X) (hd0 : Dominates R' R0) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InIntrinsicUnitBall (pullback X π) R'' P Q) :
    InUnitBall (pullback X π) B P Q := by
  obtain ⟨hsg, ⟨ηP, ηQ, h1, h2, h3⟩, hm⟩ := h
  refine ⟨R', hR', sameGeometricCenter_of_dominates hsg hd, ⟨ηP.comp (Subalgebra.inclusion hd.1).toRingHom,
    ηQ.comp (Subalgebra.inclusion hd.1).toRingHom, fun x hx => h1 _ hx, fun x hx => h2 _ hx, ?_⟩,
    fun m hm' => hm m (mem_boundaryMonoid_pullback_of_dominates hV hX π hL hd hR0 hd0 hm')⟩
  have hle : Ideal.span {x : R' | (x : K) ∈ pullback X π R'} ≤
      (Ideal.span {x : R'' | (x : K) ∈ pullback X π R''}).comap (Subalgebra.inclusion hd.1).toRingHom := by
    rw [Ideal.span_le]
    intro y hy
    exact Ideal.subset_span (s := {x : R'' | (x : K) ∈ pullback X π R''}) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.pullback_subset_of_dominates X π hd hy)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EvaluationOnCenter.isChartFreeNear_comp (Subalgebra.inclusion hd.1).toRingHom (fun x hx => hle hx) h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallUnderBlowup.exists_isCenter_mem_normalizedBlowup [LogGeometryFoundations Λ] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {Y W : PointSpace Λ K} (hCy : UntiltFieldIsValued Vp) (hW : F.IsBlowupModel W)
    (hYW : IsOpenSubspace Y W) (hinv : F.G.IsCoveredByHomogeneousCharts Y) {I : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal Y I) {P : UntiltPoint Vp Λ K tb}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F Y) : ∃ R ∈ normalizedBlowup Y I, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ tb K p O Vp hCy P
  obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, -⟩, -⟩ := hP
  have hc' := (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R).1 hc
  obtain ⟨R0, hR0, hd⟩ := ((ModelAxioms.modelProperties Λ).var hW).2.2.1.1 R (hYW.1 hR)
  have ht : w ∈ F.tube F.X :=
    ⟨by rw [hw.1]; exact h1, by rw [hw.1]; exact h2, R0, hR0, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc' hd⟩
  obtain ⟨R', hR', hc2⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties Λ) (ModelAxioms.modelProperties Λ) hW hYW hinv hI ht hR hc'
  exact ⟨R', hR', (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R').2 hc2⟩

end

section
variable {Λ K : Type u} [CommRing Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations Λ] [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ}
  {nb : ℕ} {tb : Fin nb → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallUnderBlowup.inUnitBall_normalizedBlowup_of_const_untiltIdealNorm (hAC : MonicPolynomialsHaveRoots Vp)
    (F : EquivariantBoundaryVariety Λ K j) (hT5 : UnitBallEqChartBallOne Vp tb F) (hInUnitBallOfSubset : InUnitBallOfConstNormOnBallOfSubset Vp tb F)
    {W V Mv : PointSpace Λ K} {I0 : IdealSheaf Λ K} (hWv : IsNormalVariety W) (hWX : LiesOver W F.X) (hWinv : F.G.IsCoveredByHomogeneousCharts W)
    (hMv : F.IsBlowupModel Mv) (hVM : IsOpenSubspace V Mv) (hVinv : F.G.IsCoveredByHomogeneousCharts V) (hVW : LiesOver V W)
    (hVs : ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) (hI0 : F.IsAdmissibleIdeal W I0) {P : UntiltPoint Vp Λ K tb} (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V)
    (hc : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W I0 Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W I0 P) :
    ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q → InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W I0) P Q := by
  intro Q hQ
  obtain ⟨Rp, hRp, hcp⟩ := hP.1.2.2.1
  have hVv : IsNormalVariety V := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hMv hVM ⟨Rp, hRp⟩).1
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun _ hR => (ModelAxioms.varietyProperties Λ).pt hVv hR⟩
  have hpl := (ModelAxioms.idealSheafProperties Λ).pull_idl hWv hVV hVW hI0.1
  have hXv : IsNormalVariety F.X := F.var
  have hloc : ∀ {A : PointSpace Λ K}, IsNormalVariety A → ∀ {R}, R ∈ A → IsLocalSubalgebra R := fun hA _ hR =>
    ((ModelAxioms.chartAxioms Λ).pt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.isChartPoint_of_mem (ModelAxioms.varietyProperties Λ) hA hR)).1
  have hco : IsCosupportedIn V (pullback W I0) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) := by
    intro R hR
    obtain ⟨R1, hR1, hd1⟩ := hVW R hR
    have e := (ModelAxioms.idealSheafProperties Λ).pull_pull (J := F.π) hXv hWv hWX (hloc hVv hR) ⟨R1, hR1, hd1⟩
    have h := hpl.2.1 _ hI0.2.2 R hR
    rw [e] at h
    exact h
  have hIinv : F.G.IsHomogeneousIdeal V (pullback W I0) := hpl.2.2 F.G hWinv hVinv hI0.2.1
  obtain ⟨R2, hR2, hc2⟩ := exists_isCenter_mem_normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hMv hVM hVinv
    ⟨hpl.1, hIinv, hco⟩ hP
  have hPY : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (normalizedBlowup V (pullback W I0)) :=
    ⟨⟨hP.1.1, hP.1.2.1, ⟨R2, hR2, hc2⟩, hP.1.2.2.2⟩, hP.2⟩
  have hT := hT5 hAC V Mv hVM hVs P hP
  have hB := hInUnitBallOfSubset hAC (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) V
    (normalizedBlowup V (pullback W I0)) (pullback W I0) ⟨Mv, hMv, hVM⟩ hpl.1 hco subset_rfl P hPY 1 le_rfl ?_ Q ((hT Q).1 hQ)
  · obtain ⟨R3, hMemBlowup, hsg⟩ := hB
    obtain ⟨R1, hR1, hd31⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hMemBlowup
    obtain ⟨RW, hRW, hd1W⟩ := hVW R1 hR1
    have hd3W := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd31 hd1W
    have hYv := (ModelAxioms.normalizedBlowupProperties Λ).var hVv hpl.1
    have hpt3 := (ModelAxioms.chartAxioms Λ).pt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.isChartPoint_of_mem (ModelAxioms.varietyProperties Λ) hYv.1 hMemBlowup)
    obtain ⟨g, hg⟩ := hYv.2.2.1 R3 hMemBlowup
    have e1 := (ModelAxioms.idealSheafProperties Λ).pull_pull (J := I0) hWv hVv hVW hpt3.1 ⟨R1, hR1, hd31⟩
    have e2 := (ModelAxioms.idealSheafProperties Λ).pull_at (J := I0) hWv hRW hpt3.1 hd3W
    obtain ⟨R', hR', hd3'⟩ := (ModelAxioms.normalizedBlowupProperties Λ).up hWv hI0.1 hRW hpt3.1 hpt3.2.1 hd3W
      ⟨g, by rw [← e2, ← e1]; exact hg⟩
    obtain ⟨R0, hR0, hd'0⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W I0) hWX R' hR'
    exact inUnitBall_pullback_of_inIntrinsicUnitBall (ModelAxioms.varietyProperties Λ) hXv F.π hpt3.1 hd3' hR' hR0 hd'0 hsg
  · intro Q' hb _
    have hQ' := (hT Q').2 hb
    obtain ⟨R', hR', hs, -⟩ := hQ'
    rw [WindowHypotheses.untiltIdealNorm_pullback (ModelAxioms.pointProperties Λ) hWv hVv hVW hI0.1 Q' ⟨R', hR', hs.2.1⟩,
      WindowHypotheses.untiltIdealNorm_pullback (ModelAxioms.pointProperties Λ) hWv hVv hVW hI0.1 P ⟨Rp, hRp, hcp⟩]
    exact hc Q' ((hT Q').2 hb)
end

end UnitBallUnderBlowup
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallUnderBlowup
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.unitBallEqOfBlowupAgreement_of_unitBallEqChartBallOne (Λ : Type u) [CommRing Λ] [LogGeometryFoundations Λ]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {nb : ℕ} {tb : Fin nb → Λ}
    (hEquivariantBoundary : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), F.p = p → BoundaryContainsParameters F tb →
      (∀ R ∈ F.X, IsPrincipalAt F.π R) → UnitBallEqChartBallOne Vp tb F ∧ UnitBallUnderBlowup.InUnitBallOfConstNormOnBallOfSubset Vp tb F) :
    LogStepPreservation.UnitBallEqOfBlowupAgreement Λ Vp tb := by
  intro hAC K _ _ _ j F hFp hsc hπ W W₀ Oc W' I' J'' Iw P ⟨Wm, hWm, hWWm⟩ ⟨Wm0, hWm0, hW0m⟩ hOc0 hOcW hWinv hOcinv
    hJ'' hIw hI' hover hsnc0 hW'o hW'inv hW's hP hcOc hC1 hC2 Q
  obtain ⟨hT5, hInUnitBallOfConstNormOnBall⟩ := hEquivariantBoundary K j F hFp hsc hπ
  obtain ⟨Ro, hRo, hco⟩ := hcOc
  have hWv := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWWm ⟨Ro, hOcW.1 hRo⟩
  have hW0v := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hWm0 hW0m ⟨Ro, hOc0.1 hRo⟩
  have hYv := (ModelAxioms.normalizedBlowupProperties Λ).var hWv.1 hJ''.1
  have hYinv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W J'') := hYv.2.2.2 F.G hWinv hJ''.2.1
  obtain ⟨M, hM, hYM⟩ := LogStepPreservation.exists_isBlowupModel_isOpenSubspace_normalizedBlowup (F := F) (ModelAxioms.normalizedBlowupProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWWm ⟨Ro, hOcW.1 hRo⟩
    hWinv hJ''
  have hpre := (ModelAxioms.varietyProperties Λ).preim hYv.1 hWv.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W J'') hOcW
  have hV1o : IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) (normalizedBlowup W J'') := hpre.1
  have hV1inv : F.G.IsCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) := hpre.2 F.G hYinv hOcinv
  have hV1M : IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) M := LogStepPreservation.isOpenSubspace_trans hV1o hYM
  have hV1s : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R := by
    intro R hR
    rw [hover] at hR
    exact hsnc0 R hR.1
  have hV1W : LiesOver (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) W :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_of_subset hV1o.1) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W J'')
  have hY'v := (ModelAxioms.normalizedBlowupProperties Λ).var hWv.1 hIw.1
  obtain ⟨M', hM', hY'M⟩ := LogStepPreservation.exists_isBlowupModel_isOpenSubspace_normalizedBlowup (F := F) (ModelAxioms.normalizedBlowupProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWWm ⟨Ro, hOcW.1 hRo⟩
    hWinv hIw
  have hW'M : IsOpenSubspace W' M' := LogStepPreservation.isOpenSubspace_trans hW'o hY'M
  have hW'W : LiesOver W' W :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_of_subset hW'o.1) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W Iw)
  have hovW : ∀ R ∈ normalizedBlowup W J'', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc := by
    intro R hR hc
    obtain ⟨R1, hR1, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR
    have e : R1 = Ro :=
      PointShadow.isCenter_unique (ModelAxioms.pointProperties Λ) hWv.1 hR1 (hOcW.1 hRo) (PointShadow.isCenter_of_dominates hc hd) hco
    exact ⟨hR, Ro, hRo, e ▸ hd⟩
  have hovW0 : ∀ R ∈ normalizedBlowup W₀ I', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc := by
    intro R hR hc
    obtain ⟨R1, hR1, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR
    have e : R1 = Ro :=
      PointShadow.isCenter_unique (ModelAxioms.pointProperties Λ) hW0v.1 hR1 (hOc0.1 hRo) (PointShadow.isCenter_of_dominates hc hd) hco
    have h : R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W₀ I') Oc := ⟨hR, Ro, hRo, e ▸ hd⟩
    rw [← hover] at h
    exact h
  have hPW : P ∈ boundaryPoints (Vp := Vp) (t := tb) F W :=
    ⟨⟨hP.1.1, hP.1.2.1, ⟨Ro, hOcW.1 hRo, hco⟩, hP.1.2.2.2⟩, hP.2⟩
  obtain ⟨R₀, hR₀, hc₀⟩ := UnitBallUnderBlowup.exists_isCenter_mem_normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hWm hWWm hWinv hJ'' hPW
  have hPV1 : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) :=
    ⟨⟨hP.1.1, hP.1.2.1, ⟨R₀, hovW R₀ hR₀ hc₀, hc₀⟩, hP.1.2.2.2⟩, hP.2⟩
  have eA : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W₀ I') P Q →
      InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) P Q :=
    fun Q ⟨R, hR, hs, hm⟩ => ⟨R, hovW0 R hR hs.1, hs, hm⟩
  have eA' : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) P Q →
      InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W₀ I') P Q := by
    rintro Q ⟨R, hR, hs, hm⟩
    rw [hover] at hR
    exact ⟨R, hR.1, hs, hm⟩
  have eB : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W J'') P Q →
      InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) P Q :=
    fun Q ⟨R, hR, hs, hm⟩ => ⟨R, hovW R hR hs.1, hs, hm⟩
  have eB' : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc) P Q →
      InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W J'') P Q :=
    fun Q ⟨R, hR, hs, hm⟩ => ⟨R, hR.1, hs, hm⟩
  obtain ⟨Rw', hRw', hcw'⟩ := hP.1.2.2.1
  have eC : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W Iw) P Q → InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) W' P Q := by
    rintro Q ⟨R, hR, hs, hm⟩
    have e : R = Rw' := PointShadow.isCenter_unique (ModelAxioms.pointProperties Λ) hY'v.1 hR (hW'o.1 hRw') hs.1 hcw'
    subst e
    exact ⟨R, hRw', hs, hm⟩
  have eC' : ∀ Q, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) W' P Q → InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (normalizedBlowup W Iw) P Q :=
    fun Q ⟨R, hR, hs, hm⟩ => ⟨R, hW'o.1 hR, hs, hm⟩
  constructor
  · intro hQ
    exact eC _ (UnitBallUnderBlowup.inUnitBall_normalizedBlowup_of_const_untiltIdealNorm hAC F hT5 hInUnitBallOfConstNormOnBall hWv.1 hWv.2 hWinv hM hV1M hV1inv hV1W hV1s hIw hPV1
      (fun Q' h => hC1 Q' (eB' _ h)) Q (eA _ hQ))
  · intro hQ
    exact eA' _ (eB _ (UnitBallUnderBlowup.inUnitBall_normalizedBlowup_of_const_untiltIdealNorm hAC F hT5 hInUnitBallOfConstNormOnBall hWv.1 hWv.2 hWinv hM' hW'M hW'inv hW'W hW's hJ'' hP
      (fun Q' h => hC2 Q' (eC' _ h)) Q hQ))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

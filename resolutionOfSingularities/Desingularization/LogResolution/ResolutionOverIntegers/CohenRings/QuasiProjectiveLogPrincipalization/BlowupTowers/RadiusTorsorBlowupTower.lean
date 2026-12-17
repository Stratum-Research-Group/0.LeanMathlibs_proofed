import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TubeCoveredByUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominationByMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalizingTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.isPrincipalAt_pullback_boundaryIdeal (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s : IdealSheaf Λ K) :
    ∀ R ∈ normalizedBlowup F.X s, IsPrincipalAt (pullback F.X F.π) R := by
  rintro R ⟨R0, hR0, -, -, -, A, -, hA, hd⟩
  obtain ⟨g, hg⟩ := hπ R0 hR0
  exact ⟨g, by rw [hI.pull_at F.var hR0 (hB.spec_iff.1 hA).1 hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.blowupLogRegularLocus_isNormalVariety (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t) {j : ℕ}
    {F : EquivariantBoundaryVariety Λ K j} (hsc : BoundaryContainsParameters F t) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s : IdealSheaf Λ K} (hs : F.IsAdmissibleIdeal F.X s)
    (hne : (blowupLogRegularLocus F s).Nonempty) :
    IsNormalVariety (blowupLogRegularLocus F s) ∧ IsOpenSubspace (blowupLogRegularLocus F s) (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts (blowupLogRegularLocus F s) := by
  have hg := hGO K j F hsc (normalizedBlowup F.X s) ⟨s, hs, rfl⟩
  have hp := fun R hR (_ : IsLogRegular (pullback F.X F.π) R) =>
    Or.inl (b := IsSncAt (pullback F.X F.π) R) (isPrincipalAt_pullback_boundaryIdeal hB hI hπ s R hR)
  exact ⟨hV.openVar K (blowupLogRegularLocus F s) (normalizedBlowup F.X s) (hN.var F.var hs.1).1 (hg.1 hp) hne, hg.1 hp, hg.2.1 hp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.exists_normalizedBlowup_isSncDomain (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ t) {F : EquivariantBoundaryVariety Λ K 0}
    (hsc : BoundaryContainsParameters F t) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hG2 : ExistsStableLogBlowupPrincipalizing Vp F (IsHomogeneousCosupported F) κ t) (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ) (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t F) {s₀ : IdealSheaf Λ K}
    (hs : F.IsAdmissibleIdeal F.X s₀) (hw₀ : ∃ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w) :
    ∃ m : IdealSheaf Λ K, IsCoherentIdeal (blowupLogRegularLocus F s₀) m ∧ F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s₀) m ∧
      (∀ R ∈ blowupLogRegularLocus F s₀, IsMonomialIdealAt (frameBoundaryIdeal F) m R) ∧ (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s₀) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) ∧
      IsSncDomain F (fun _ => True) (normalizedBlowup (blowupLogRegularLocus F s₀) m) ∧
      (∀ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w → ∃ R ∈ normalizedBlowup (blowupLogRegularLocus F s₀) m, w.IsCentredAt R) := by
  have h1 := isAdmissibleIdeal_unitIdeal hV hI F
  obtain ⟨s', m, hs', hm1, hm2, hm3, hmo, hsnc, hcen, -⟩ :=
    hG2 hAC hBoundedSeminormsArePullbacks hBE s₀ unitIdeal ⟨hs, hs⟩ ⟨h1, h1⟩
  obtain ⟨w₀, hw₀L, hw₀⟩ := hw₀
  obtain ⟨R₀, hR₀, hc₀, -⟩ := hcen w₀ hw₀L hw₀
  have hne : (blowupLogRegularLocus F s₀).Nonempty := by
    obtain ⟨R, hR, hG, -⟩ := hw₀
    exact ⟨R, hR, hG⟩
  obtain ⟨hgv, -, hgi⟩ := blowupLogRegularLocus_isNormalVariety hB hV hI hN hGO hsc hπ hs hne
  have hinv := (hN.var hgv hm1).2.2.2 F.G hgi hm2
  refine ⟨m, hm1, hm2, hm3, hsnc, ⟨⟨_, ⟨s', hs'.1, rfl⟩, hmo⟩, ⟨R₀, hR₀⟩, hsnc, hinv, trivial⟩,
    fun w hw h => ?_⟩
  obtain ⟨R, hR, hc, -⟩ := hcen w hw h
  exact ⟨R, hR, hc⟩

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.IsBlowupTower (t : Fin mt → Λ) (F₂ : EquivariantBoundaryVariety Λ K₂ (0 + 1)) (V₀ : PointSpace Λ K₂) (T : K₂) (I₀ : IdealSheaf Λ K₂) (r₀ L : ℕ)
    (Vs : ℕ → PointSpace Λ K₂) (Is Js : ℕ → IdealSheaf Λ K₂) (Ds : ℕ → ℕ) : Prop :=
  Vs 0 = V₀ ∧ (∀ i ≤ L, WindowHypotheses (p := p) F₂ (fun _ => True) (Vs i) (pullback V₀ (principalIdeal T)) r₀) ∧
    (∀ i < L, IsTowerLevel (Vp := Vp) (t := t) F₂ (fun _ _ => False) (Vs i) (Vs (i + 1)) (pullback V₀ (principalIdeal T)) (pullback V₀ I₀)
        (Is i) (Js i) (Ds i) ∧ Vs (i + 1) = normalizedBlowup (Vs i) (Is i) ∧
      (∀ R ∈ Vs (i + 1), IsPrincipalAt (pullback (Vs i) (Js i)) R) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ (Vs i), IsConstOnUnitBall F₂ (Vs i) (Vs i) (Js i) P → IsConstOnUnitBall F₂ (Vs i) (Vs i) (Is i) P) ∧
    ∀ R ∈ Vs L, IsPrincipalAt (pullback V₀ I₀) R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.exists_radiusTorsor_blowupTower (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) {F : EquivariantBoundaryVariety Λ K 0}
    {F₂ : EquivariantBoundaryVariety Λ K₂ (0 + 1)} {T : K₂} {r₀ : ℕ} (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ)
    (hT0 : StablePrincipalization.RadiusTorsorResolutionIsDomain Vp F F₂ (fun _ => True) (fun _ => True))
    (hTow : ExistsBlowupTowerOfStablePullback (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hT4 : PrincipalAtTowerTop (Vp := Vp) (t := t) F₂ (fun _ _ => False) (fun _ => True) κ)
    (hWin : WindowPropertiesWithoutLevelIdeals (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hSK : StablePullbackOnBlowupOpen (Vp := Vp) (t := t) F₂ (fun _ _ => False) (IsHomogeneousCosupported F₂) (fun _ => True))
    (hPQ : PullToExtensionIsAdmissible Λ) (hPL : ExistsBoundaryPowLeOnRadiusTorsor Λ Vp t)
    (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hr₀ : 0 < r₀) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (htr : RadiusExponentLargeEnough p F₂ r₀) (hQP : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F))
    {V : PointSpace Λ K} (hVd : IsSncDomain F (fun _ => True) V) {I : IdealSheaf Λ K} (hIq : F.IsAdmissibleIdeal F.X I) :
    ∃ (m₀ : IdealSheaf Λ K₂) (V₀ : PointSpace Λ K₂), IsCoherentIdeal (radiusTorsor F V r₀ T) m₀ ∧ F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) m₀ ∧
      (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) m₀ R) ∧ V₀ = normalizedBlowup (radiusTorsor F V r₀ T) m₀ ∧
      IsSncDomain F₂ (fun _ => True) V₀ ∧ F₂.IsAdmissibleIdeal V₀ (pullToExtension F.X I) ∧
      (∀ w ∈ F.tube V ∩ F.normSphere, ∃ w₂ ∈ F₂.tube V₀ ∩ F₂.normSphere, w₂.RestrictsTo w) ∧
      ∃ (L : ℕ) (Vs : ℕ → PointSpace Λ K₂) (Is Js : ℕ → IdealSheaf Λ K₂) (Ds : ℕ → ℕ),
        IsBlowupTower Vp t F₂ V₀ T (pullToExtension F.X I) r₀ L Vs Is Js Ds := by
  obtain ⟨V₀, m₀, hm1, hm2, hm3, hV₀, hV₀d, hWH, hlift⟩ := hT0 hAC V r₀ T hVd hQP hπ hr₀ hRadiusTorsor htr
  obtain ⟨hPQ1, hPQ2⟩ := hPQ K K₂ 0 F F₂ T r₀ I hRadiusTorsor hπ hr₀ hIq
  obtain ⟨W₀, hW₀, hV₀W⟩ := hV₀d.1
  obtain ⟨hV₀v, hV₀X⟩ := isNormalVariety_of_isOpenSubspace hV hM hW₀ hV₀W hV₀d.2.1
  have hq0 := isAdmissibleIdeal_pullback hB hV hI F₂.var hV₀v hV₀X (liesOver_self F₂.X) F₂.inv hV₀d.2.2.2.1 hPQ1
  have hq : F₂.IsAdmissibleIdeal V₀ (pullToExtension F.X I) := isAdmissibleIdeal_congr hq0 (fun R hR =>
    hPQ2 R (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hV₀v hR) (hV₀X R hR))
  obtain ⟨M, hM'⟩ := hPL K K₂ 0 F F₂ T r₀ I hRadiusTorsor hπ hr₀ hIq
  obtain ⟨Vs, Is, Js, Ds, h0, hwin, hstep⟩ := hTow hAC hWin (fun _ _ _ _ _ _ _ _ _ => trivial) hSK
    (stableOfEqOn_isHomogeneousCosupported F₂) V₀ (principalIdeal T) (pullToExtension F.X I) r₀ (r₀ * M + 1) hWH hq hq
  refine ⟨m₀, V₀, hm1, hm2, hm3, hV₀, hV₀d, hq, hlift, r₀ * M + 1, Vs, Is, Js, Ds, h0, hwin, hstep, ?_⟩
  have hT := hT4 hAC hBoundedSeminormsArePullbacks (fun _ _ _ _ _ _ _ _ _ => trivial) Vs Is Js Ds (principalIdeal T) (pullToExtension F.X I) r₀ M
    (r₀ * M + 1) (h0 ▸ hWH) (h0 ▸ hq) (h0 ▸ hM' W₀ V₀ hW₀ hV₀W) le_rfl
    (fun i hi => h0 ▸ (hstep i hi).1) (fun i hi => (hstep i hi).2.2.1)
  rwa [h0] at hT

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses

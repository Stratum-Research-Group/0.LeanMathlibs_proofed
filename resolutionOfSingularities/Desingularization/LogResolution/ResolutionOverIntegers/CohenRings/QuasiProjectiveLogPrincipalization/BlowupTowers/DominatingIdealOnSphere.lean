import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominatingIdealOfAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialDominationOfConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterInDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PerfectValuationWithBigResidue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution in
theorem existsDominatingIdealOnSphere_of_forall_isAdmissibleIdeal {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hPt : ValuativePointProperties Λ) (hPS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.SeenOfLogBlowup Λ tb)
    (F : EquivariantBoundaryVariety Λ K 0) (hsc : BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (hDominatingIdeal : ∀ s₀ I : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X s₀ → F.IsAdmissibleIdeal F.X I → (∃ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w) →
      ExistsRegularLogBlowupDescent F s₀ I) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ExistsDominatingIdealOnSphere F := by
  intro s₀ I hs hI'
  by_cases hw : ∃ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w
  · obtain ⟨m, t₀, D, hm1, hm2, hm3, hm4, ht, hD, hDp, hcen⟩ := hDominatingIdeal s₀ I hs hI' hw
    refine ⟨t₀, ht, fun w hwL hw1 => ?_⟩
    obtain ⟨⟨R, hRD, hc⟩, h3⟩ := hcen w hwL hw1
    obtain ⟨hG, hPrincipalAt, hPs⟩ := hDp R hRD
    refine ⟨isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt ht hI' (hD hRD) hG hc hPrincipalAt,
      isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt ht hs (hD hRD) hG hc hPs, fun hsI => ?_⟩
    obtain ⟨m', hm'1, hm'2, hm'3, R', hR'D, hR'n, hc'⟩ := h3 hsI
    exact hPS K 0 F hsc hπ s₀ t₀ m m' R' w hs ht hm1 hm2 hm3 hm4 hm'1 hm'2 hm'3 hR'n (hD hR'D) hwL hc'
  · exact ⟨s₀, hs, fun w hwL hw1 => (hw ⟨w, hwL, hw1⟩).elim⟩

theorem existsDominatingIdealOnSphereOfInvertible_of_seenOfLogBlowup (hFN : FiniteNormalization Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hOf : SeminormPointLiftsToUntiltPoint Λ tb κ p)
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ tb) (hWP : TorusWindowPropositionWithoutLevelIdeals Λ p κ red sb tb φb)
    (hG1 : TorusFrameHypotheses.StableExtensionOnTorusFrames Λ p κ red sb tb φb) (hG2 : TorusFrameHypotheses.LogRegularStepOnTorusFrames Λ p κ red sb tb φb) (hT0 : InitialTorsorConditionOnTorusFrames Λ p κ red sb tb φb)
    (hTow : TorusFrameHypotheses.ExistsBlowupTowerOnTorusFrames Λ p κ red sb tb φb) (hT4 : TorusFrameHypotheses.PrincipalAtTowerTopOnTorusFrames Λ p κ red sb tb φb) (hT5 : TorusFrameHypotheses.ConstancyPreservedOnTorusFrames Λ p κ red sb tb φb)
    (hDescentOnTorusFrames : TorusFrameHypotheses.DescentOnTorusFrames Λ p κ red sb tb φb) (hStablePullback : StablePullbackOnTorusFrames Λ p κ red sb tb φb)
    (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ tb) (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup Λ tb) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible Λ)
    (hPS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.SeenOfLogBlowup Λ tb) (hLC : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor Λ tb) (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red sb tb φb)
    (hPL : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), TorusFrameHypotheses.ExistsBoundaryPowLeOnRadiusTorsor Λ Vp tb) :
    ExistsDominatingIdealOnSphereOfInvertible Λ p κ red sb tb φb := by
  intro hD K _ _ _ F hX
  have := hD.charZero
  have := hD.isDomain
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD
  have hN := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN
  have hPt := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD
  have hπ := hX.2
  obtain ⟨O, _, _, _, Vp, hAC, hBoundedSeminormsArePullbacks, hRC⟩ := existsPerfectValuationWithBigResidue Λ p κ
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (functionFieldTrdegFinite hD K F hX)
  have hr₀ : 0 < 4 * (mt + 1 + (n + 1) + eb) + 1 := Nat.succ_pos _
  obtain ⟨K₂, _, _, _, _, _, F₂, T, hRadiusTorsor⟩ := existsRadiusTorsor_of_existsRadiusTorsorFrame hFN hRadiusTorsorFrame hD K F hX _ hr₀
  have : FaithfulSMul K K₂ := (faithfulSMul_iff_algebraMap_injective K K₂).2 (algebraMap K K₂).injective
  have htd : Algebra.trdeg Λ K₂ = ((n + 1 : ℕ) : Cardinal) := by
    rw [← trdeg_add_eq Λ K (A := K₂), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport.trdeg_eq_one_of_adjoin_transcendental_eq_top hRadiusTorsor.1 hRadiusTorsor.2.1, hn]; push_cast; rfl
  have hF₂p : F₂.p = p := hRadiusTorsor.2.2.2.2.1.trans F.pe
  have hsc₂ : BoundaryContainsParameters F₂ tb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame F.algebraMap_mem_boundaryIdeal hRadiusTorsor
  have hπ₂ : ∀ R ∈ F₂.X, IsPrincipalAt F₂.π R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_of_isRadiusTorsorFrame hB hV F.var
    (fun R hR => by unfold IsPrincipalAt; rw [hI.pull_self F.var F.idl hR]; exact hπ R hR) hRadiusTorsor
  have htr : RadiusExponentLargeEnough p F₂ (4 * (mt + 1 + (n + 1) + eb) + 1) := fun W hW R hR h1 δ hδ => by
    have := DepthDimension.dimAddPDegreeEq_unique hδ (dimAddPDegreeEq_of_mem_boundary hD hFN F₂ hsc₂ W hW R hR h1)
    rw [this, htd, Cardinal.toNat_natCast]
  have hBE := tubeCoveredByUntiltPoints_of_boundaryContainsParameters Vp hV hI hOf hAC hBoundedSeminormsArePullbacks F.toEquivariantBoundaryVariety F.pe F.algebraMap_mem_boundaryIdeal
  have hBE₂ := tubeCoveredByUntiltPoints_of_boundaryContainsParameters Vp hV hI hOf hAC hBoundedSeminormsArePullbacks F₂ hF₂p hsc₂
  have hOP : StandardUntiltHypotheses Λ p κ red sb tb φb F.toEquivariantBoundaryVariety Vp := ⟨hD, F.pe, F.algebraMap_mem_boundaryIdeal, hBoundedSeminormsArePullbacks, hCy, hRC, hBE⟩
  have hOP₂ : StandardUntiltHypotheses Λ p κ red sb tb φb F₂ Vp := ⟨hD, hF₂p, hsc₂, hBoundedSeminormsArePullbacks, hCy, hRC, hBE₂⟩
  have hWin := hWP hD K₂ 1 ⟨F₂, hF₂p, hsc₂, hπ₂⟩ O Vp hBoundedSeminormsArePullbacks hCy hRC hBE₂
  refine existsDominatingIdealOnSphere_of_forall_isAdmissibleIdeal hV hI hN hPt hPS F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal hπ (fun s₀ I hs hIq hw => ?_)
  exact exists_dominatingIdeal_of_isAdmissibleIdeal Vp hB hV hI hN hM hPt (BlowupFoundationsOfFrobeniusLift.untiltPointHasSeminorm Λ hD) hGO hEQ hPQ (hPL O Vp)
    (constOnUnitBallOfDominatedByMonomials Λ Vp tb (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN)) (dominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary hD Vp hAC hBoundedSeminormsArePullbacks hM2)
    (constantOfPrincipal_of_normalizedBlowupVariety Λ Vp tb (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN))
    (constOnUnitBallOfRadiusTorsor Λ Vp tb hPt hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) hI hN) (radiusTorsorDominatesBase hD)
    (radiusQuotientIsUnitOverTorsor hD) (existsCenterInDescent hD hFN) hLC F.algebraMap_mem_boundaryIdeal hF₂p hsc₂ hπ₂
    (radiusHypothesisPersists_of_chartAxioms F₂ _ _ hB hV hI hN hM (dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red sb tb φb hFN hD K₂ _ F₂ hsc₂))
    (hG2 K 0 F.toEquivariantBoundaryVariety O Vp hOP hπ) (hG1 K₂ 1 F₂ O Vp hOP₂) (hT0 hD K K₂ 0 F.toEquivariantBoundaryVariety F₂ O Vp F.algebraMap_mem_boundaryIdeal hOP₂.2)
    (hTow K₂ 1 F₂ O Vp hOP₂) (hT4 K₂ 1 F₂ O Vp hOP₂) (hT5 K₂ 1 F₂ O Vp hOP₂) hWin (hStablePullback K₂ 1 F₂ O Vp hOP₂)
    (hDescentOnTorusFrames K K₂ 0 F.toEquivariantBoundaryVariety F₂ O Vp hOP) (RadiusVariableDescent.descentOpenOfOpen_of_frobeniusLiftBase hD hFN _ F₂) (RadiusVariableDescent.descentOpenInLogBlowup_of_existsRadiusTorsorFrame hD hFN hRadiusTorsorFrame hD3 _ F₂ F.algebraMap_mem_boundaryIdeal) hAC hBoundedSeminormsArePullbacks hCy hBE hBE₂
    hRadiusTorsor hr₀ hπ htr (nonemptyQuasiProjectiveSections hFN hD K F hX) s₀ I hs hIq hw

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

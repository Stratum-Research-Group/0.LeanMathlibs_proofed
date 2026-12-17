import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MutuallyBoundedLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GermGluingNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LeafGoodCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {n : ℕ} {tb : Fin n → Λ}

theorem sequenceEquiv_of_principal_boundaryIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hM3 : MonomialHullIsCoherentMonomial Λ)
    (hPQ : PullbackIsAdmissibleIdeal Λ) (hLR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsSncLogResolution Λ tb) (hGB : MonomialBoundDescendsFromLogRegularBlowup Λ tb) (hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ tb) (hBB : MonomialBoundDescendsFromBlowup Λ tb)
    (hEQ : ExistsSncBlowupsCentringDominatedPoints Λ tb) [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (htr : ∀ (s t : StableModel F) J (w : NormSphere F), F.IsAdmissibleIdeal F.X J → IsMonomiallyBoundedAt t s.1 w → IsMonomiallyBoundedAt s J w → IsMonomiallyBoundedAt t J w) :
    IdealGluing.ExistsModelsWithCommonPrincipalCenter F := by
  intro s t J hJ
  by_cases hs : ∃ w : NormSphere F, IsMonomiallyBoundedAt s J w
  · obtain ⟨Is, Vs, hls, downs, cens, eqs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.exists_leaf_equiv_goodCenter hB hV hN hI hP hM hGO hTR hM3 hPQ hLR hGB hMonomialBoundOnBlowup hBB hsc hπ s hJ hs
    by_cases ht : ∃ w : NormSphere F, IsMonomiallyBoundedAt t J w
    · obtain ⟨It, Vt, hlt, downt, cent, eqt⟩ :=
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.exists_leaf_equiv_goodCenter hB hV hN hI hP hM hGO hTR hM3 hPQ hLR hGB hMonomialBoundOnBlowup hBB hsc hπ t hJ ht
      obtain ⟨Vst, hc1, -, hpt⟩ := hEQ K 0 F hsc 1 ![Is, It] ![Vs, Vt] (fun l => by fin_cases l; exacts [hls, hlt])
      obtain ⟨mm0, h0I, h0Inv, h0M, h0eq, h0S⟩ := hc1 0
      obtain ⟨mm1, h1I, h1Inv, h1M, h1eq, h1S⟩ := hc1 1
      have hm0 : IsInvariantMonomialIdeal F Vs mm0 := ⟨h0I, h0Inv, h0M⟩
      have hm1 : IsInvariantMonomialIdeal F Vt mm1 := ⟨h1I, h1Inv, h1M⟩
      have hS0 : ∀ R ∈ normalizedBlowup Vs mm0, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := fun R hR => h0S R (by rw [h0eq]; exact hR)
      have hS1 : ∀ R ∈ normalizedBlowup Vt mm1, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := fun R hR => h1S R (by rw [h1eq]; exact hR)
      have hVsv := (isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen Λ hV hN hls).2.2
      have hVtv := (isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen Λ hV hN hlt).2.2
      obtain ⟨B1, hB1, hY1⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties Λ hM hN K 0 F Is Vs mm0 hls.1 hls.2.1 hls.2.2.1 hls.2.2.2.1
        ⟨h0I, h0Inv, MonomialBoundedness.isCosupportedIn_of_isMonomialIdealAt hVsv h0I h0M⟩
      obtain ⟨B2, hB2, hY2⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties Λ hM hN K 0 F It Vt mm1 hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2.1
        ⟨h1I, h1Inv, MonomialBoundedness.isCosupportedIn_of_isMonomialIdealAt hVtv h1I h1M⟩
      have tops := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.equiv_and_goodCenter_of_logBlowup_isOpenIn hB hV hN hI hP hM hMonomialBoundOnBlowup hBB hsc hls downs cens hm0 hS0 hB1 hY1
      have topt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.equiv_and_goodCenter_of_logBlowup_isOpenIn hB hV hN hI hP hM hMonomialBoundOnBlowup hBB hsc hlt downt cent hm1 hS1 hB2 hY2
      refine ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩, fun w hw => ⟨(tops w hw).1, (tops w hw).2.1⟩,
        fun w hw => ⟨(topt w hw).1, (topt w hw).2.1⟩, fun w hws hwt hst => ?_⟩
      obtain ⟨es, -⟩ := eqs w hws
      obtain ⟨et, -⟩ := eqt w hwt
      have p1 : IsMonomiallyBoundedAt s It w := htr t s It w hlt.1 hst.1 et.2
      have p2 : IsMonomiallyBoundedAt ⟨Is, hls.1⟩ It w := htr s ⟨Is, hls.1⟩ It w hlt.1 es.1 p1
      have q1 : IsMonomiallyBoundedAt t Is w := htr s t Is w hls.1 hst.2 es.2
      have q2 : IsMonomiallyBoundedAt ⟨It, hlt.1⟩ Is w := htr t ⟨It, hlt.1⟩ Is w hls.1 et.1 q1
      obtain ⟨R2s, hR2s, c2s, -⟩ := cens w hws
      obtain ⟨R2t, hR2t, c2t, -⟩ := cent w hwt
      obtain ⟨R, ⟨hR0, hR1⟩, c⟩ := hpt 1 w.1 w.2 ⟨w.2.1.1, w.2.1.2.1, R2s, hR2s, c2s⟩
        ⟨w.2.1.1, w.2.1.2.1, R2t, hR2t, c2t⟩ (isDominatedByMonomials_of_isMonomiallyBoundedAt p2) (isDominatedByMonomials_of_isMonomiallyBoundedAt q2)
      rw [h0eq] at hR0
      rw [h1eq] at hR1
      obtain ⟨-, -, R3, hCentreMem, c3, hJ3⟩ := tops w hws
      have e : R = R3 := hP.cen_uniq (hN.var hVsv h0I).1 hR0 hCentreMem c c3
      subst e
      exact ⟨R, ⟨hY1.1 hR0, isLogRegular_of_isStrictNormalCrossingsPrincipal (hS0 R hR0)⟩, ⟨hY2.1 hR1, isLogRegular_of_isStrictNormalCrossingsPrincipal (hS1 R hR1)⟩, c, hJ3⟩
    · exact ⟨⟨Is, hls.1⟩, t, fun w hw => eqs w hw, fun w hw => absurd ⟨w, hw⟩ ht,
        fun w _ hwt _ => absurd ⟨w, hwt⟩ ht⟩
  · by_cases ht : ∃ w : NormSphere F, IsMonomiallyBoundedAt t J w
    · obtain ⟨It, Vt, hlt, -, -, eqt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.exists_leaf_equiv_goodCenter hB hV hN hI hP hM hGO hTR hM3 hPQ hLR hGB hMonomialBoundOnBlowup hBB hsc hπ t hJ ht
      exact ⟨s, ⟨It, hlt.1⟩, fun w hw => absurd ⟨w, hw⟩ hs, fun w hw => eqt w hw,
        fun w hws _ _ => absurd ⟨w, hws⟩ hs⟩
    · exact ⟨s, t, fun w hw => absurd ⟨w, hw⟩ hs, fun w hw => absurd ⟨w, hw⟩ ht,
        fun w hws _ _ => absurd ⟨w, hws⟩ hs⟩

end

theorem sequenceEquivAxioms_of_chartAxioms (Λ : Type u) [CommRing Λ] {n : ℕ} (tb : Fin n → Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ)
    (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ)
    (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hM3 : MonomialHullIsCoherentMonomial Λ) (hPQ : PullbackIsAdmissibleIdeal Λ)
    (hLR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsSncLogResolution Λ tb) (hGB : MonomialBoundDescendsFromLogRegularBlowup Λ tb) (hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ tb) (hBB : MonomialBoundDescendsFromBlowup Λ tb)
    (hEQ : ExistsSncBlowupsCentringDominatedPoints Λ tb) : ExistsCommonPrincipalCenterOfGermAxioms Λ tb := by
  intro K _ _ _ F hsc hAx hπ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.sequenceEquiv_of_principal_boundaryIdeal hB hV hN hI hP hM hGO hTR hM3 hPQ hLR hGB hMonomialBoundOnBlowup hBB hEQ hsc hπ hAx.2.2.2.2.1

theorem gluingForAllBases_of_sequenceEquivAxioms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (H1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsCommonPrincipalCenterOfGermAxioms Λ t) (H2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.GluedSumIdealAgreesOfPrincipalBoundary Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues Λ p κ red s t φ := by
  intro _ K _ _ _ F h hP hM hF
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing.canGlue_germOfNormSphere hP hM h (H1 K F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal h hF.2) (H2 K F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal hF.2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence

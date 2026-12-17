import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomiallyBounded
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

universe u

section

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {n : ℕ} {tb : Fin n → Λ}

theorem exists_leaf_monomial_logBlowup_of_principal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hM3 : MonomialHullIsCoherentMonomial Λ)
    (hPQ : PullbackIsAdmissibleIdeal Λ) (hLR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsSncLogResolution Λ tb) (hGB : MonomialBoundDescendsFromLogRegularBlowup Λ tb) [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s : StableModel F) {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) (hne : ∃ w : NormSphere F, IsMonomiallyBoundedAt s J w) :
    ∃ (I1 I2 m1 : IdealSheaf Λ K) (V1 : PointSpace Λ K), IsRegularInvariantOpenOfModel F I1 V1 ∧ IsInvariantMonomialIdeal F V1 m1 ∧ IsRegularInvariantOpenOfModel F I2 (normalizedBlowup V1 m1) ∧
      (∀ w : NormSphere F, w.1 ∈ F.tube V1 → ∀ J', F.IsAdmissibleIdeal F.X J' → IsMonomiallyBoundedOn F V1 J' w.1 → IsMonomiallyBoundedAt s J' w) ∧
      (∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → ∃ R1 ∈ V1, ∃ R2 ∈ normalizedBlowup V1 m1, w.1.IsCentredAt R1 ∧ w.1.IsCentredAt R2 ∧ Dominates R2 R1 ∧
        IsPrincipalAt (pullback F.X J) R2 ∧ IsPrincipalAt (pullback F.X s.1) R2) := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  obtain ⟨hWv, -, -, -, -, -⟩ := hM.var hW
  have hGOW := hGO K 0 F hsc (normalizedBlowup F.X s.1) hW
  have hPS : ∀ R ∈ normalizedBlowup F.X s.1, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R :=
    fun R hR _ => Or.inl (exists_pullback_eq_spanIn_singleton hM hP hπ hW hR)
  have hUo := hGOW.1 hPS
  have hUinv := hGOW.2.1 hPS
  set U : PointSpace Λ K := {R ∈ normalizedBlowup F.X s.1 | IsLogRegular (pullback F.X F.π) R} with hUdef
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨R00, hR00, c00, -⟩ := hw0
  have hR00U : R00 ∈ U := hR00
  have hUv : IsNormalVariety U := hV.openVar K U _ hWv hUo ⟨R00, hR00U⟩
  have hπU : ∀ R ∈ U, ∃ g, pullback F.X F.π R = spanIn R {g} := fun R hR => exists_pullback_eq_spanIn_singleton hM hP hπ hW (hUo.1 hR)
  obtain ⟨m0, hm0I, hm0M, hm0S, -, hm0Inv⟩ := hTR K 0 F hsc _ U hW hUo (fun R hR => ⟨hR.2, hπU R hR⟩)
  have hQm0 : F.IsAdmissibleIdeal U m0 := ⟨hm0I, hm0Inv hUinv, MonomialBoundedness.isCosupportedIn_of_isMonomialIdealAt hUv hm0I hm0M⟩
  obtain ⟨I1, hI1, hV1o⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties Λ hM hN K 0 F s.1 U m0 s.2 hUo ⟨R00, hR00U⟩ hUinv hQm0
  have hW1 : F.IsBlowupModel (normalizedBlowup F.X I1) := ⟨I1, hI1, rfl⟩
  obtain ⟨hW1v, -, -, hW1π, -, -⟩ := hM.var hW1
  have hV1var := hN.var hUv hm0I
  have hV1inv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup U m0) := hV1var.2.2.2 F.G hUinv (hm0Inv hUinv)
  obtain ⟨R01, hR01, c01, -⟩ := exists_isCentredAt_normalizedBlowup_dominates hB hV hN hP hM hW hUo hm0I hQm0.2.2 w0.2.1 hR00U c00
  have hl1 : IsRegularInvariantOpenOfModel F I1 (normalizedBlowup U m0) := ⟨hI1, hV1o, ⟨R01, hR01⟩, hV1inv, hm0S⟩
  obtain ⟨hHQ, hHM⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull Λ hM3 hPQ hl1 hJ
  have hπmono1 : ∀ R ∈ normalizedBlowup U m0, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R := fun R hR =>
    let ⟨_, hg⟩ := (hm0S R hR).2
    isMonomialIdealAt_self (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hW1v hW1π.1 (hV1o.1 hR)) (exists_mem_ne_zero_of_isCoherentIdeal hW1v hW1π.1 (hV1o.1 hR)) hg
  obtain ⟨m1, hm1I, hm1M, hm1S, hm1P, -, hm1Inv⟩ :=
    hLR K 0 F hsc _ (normalizedBlowup U m0) _ hW1 hV1o (fun R hR => (hm0S R hR).1) hHQ.1 hHM.2.2
  have hm1mono : IsInvariantMonomialIdeal F (normalizedBlowup U m0) m1 := ⟨hm1I, hm1Inv hV1inv hHQ.2.1, hm1M⟩
  have hQm1 : F.IsAdmissibleIdeal (normalizedBlowup U m0) m1 := ⟨hm1I, hm1Inv hV1inv hHQ.2.1, MonomialBoundedness.isCosupportedIn_of_isMonomialIdealAt hV1var.1 hm1I hm1M⟩
  obtain ⟨I2, hI2, hV2o⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties Λ hM hN K 0 F I1 (normalizedBlowup U m0) m1 hI1 hV1o ⟨R01, hR01⟩ hV1inv hQm1
  obtain ⟨R02, hR02, -, -⟩ := exists_isCentredAt_normalizedBlowup_dominates hB hV hN hP hM hW1 hV1o hm1I hQm1.2.2 w0.2.1 hR01 c01
  have hV2inv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (normalizedBlowup U m0) m1) := (hN.var hV1var.1 hm1I).2.2.2 F.G hV1inv (hm1Inv hV1inv hHQ.2.1)
  have hl2 : IsRegularInvariantOpenOfModel F I2 (normalizedBlowup (normalizedBlowup U m0) m1) :=
    ⟨hI2, hV2o, ⟨R02, hR02⟩, hV2inv, fun R hR => ⟨(hm1S R hR).1, hm1P hπmono1 R hR⟩⟩
  refine ⟨I1, I2, m1, normalizedBlowup U m0, hl1, hm1mono, hl2, fun w hw J' hJ' hps => ?_, fun w hw => ?_⟩
  · have hwU : w.1 ∈ F.tube U := by
      obtain ⟨h1, h2, R1, hR1, c1⟩ := hw
      obtain ⟨R, hR, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR1
      exact ⟨h1, h2, R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c1 hd⟩
    have := hGB K 0 F hsc _ U m0 J' w.1 hW hUo (fun R hR => ⟨hR.2, hπU R hR⟩) hm0I hm0M hJ' w.2 hwU hps
    exact isMonomiallyBoundedAt_of_isMonomiallyBoundedOn hUo.1 this
  · obtain ⟨R0, hR0, c0, T, hTm, hJT, hTv⟩ := hw
    have hR0U : R0 ∈ U := hR0
    obtain ⟨R1, hR1, c1, hd1⟩ := exists_isCentredAt_normalizedBlowup_dominates hB hV hN hP hM hW hUo hm0I hQm0.2.2 w.2.1 hR0U c0
    obtain ⟨Rx, hRx, hdx⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW (hUo.1 hR0U)
    obtain ⟨hTm1, hJT1⟩ := subset_boundaryMonoid_pullback_le_spanIn_of_dominates hI hP hRx hdx hd1 c0 c1 (hπU R0 hR0U) hTm hJT
    obtain ⟨R2, hR2, c2, hd2⟩ := exists_isCentredAt_normalizedBlowup_dominates hB hV hN hP hM hW1 hV1o hm1I hQm1.2.2 w.2.1 hR1 c1
    obtain ⟨g, hg⟩ := (hm1S R2 hR2).2
    have hJp := isPrincipalAt_pullback_of_monomialHullPullback_eq_span hV hN hI hP hM hM3 hPQ hl1 hJ w.2 hR1 c1 hTm1 hJT1 hTv c2 hd2 hg
    have hs0 : IsPrincipalAt (pullback F.X s.1) R0 := (hN.var F.var s.2.1).2.2.1 R0 (hUo.1 hR0U)
    have hsp := isPrincipalAt_pullback_of_dominates hI hP F.var hRx hdx (dominates_trans hd2 hd1) c0 c2 hs0
    exact ⟨R1, hR1, R2, hR2, c1, c2, hd2, hJp, hsp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence

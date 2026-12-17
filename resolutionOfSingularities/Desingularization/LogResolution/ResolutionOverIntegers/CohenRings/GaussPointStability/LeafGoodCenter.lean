import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LeafMonomialLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MutuallyBoundedLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {n : ℕ} {tb : Fin n → Λ}

theorem equiv_and_mem_goodLocus_of_isOpenIn_logBlowup (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ tb) (hBB : MonomialBoundDescendsFromBlowup Λ tb) [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb)
    {s : StableModel F} {Ib B m : IdealSheaf Λ K} {Vb : PointSpace Λ K} (hl : IsRegularInvariantOpenOfModel F Ib Vb) (hm : IsInvariantMonomialIdeal F Vb m) (hB : F.IsAdmissibleIdeal F.X B)
    (hY : IsOpenSubspace (normalizedBlowup Vb m) (normalizedBlowup F.X B)) {w : NormSphere F}
    (down : ∀ J', F.IsAdmissibleIdeal F.X J' → IsMonomiallyBoundedOn F Vb J' w.1 → IsMonomiallyBoundedAt s J' w) (hwb : w.1 ∈ F.tube Vb) {R : Subalgebra Λ K}
    (hR : R ∈ normalizedBlowup Vb m) (c : w.1.IsCentredAt R) (hgood : IsLogRegular (pullback F.X F.π) R) (hsp : IsPrincipalAt (pullback F.X s.1) R) :
    IdealGluing.IsMutuallyBoundedAt ⟨B, hB⟩ s w ∧ R ∈ logRegularLocus F B := by
  have hRB := hY.1 hR
  have hBp : IsPrincipalAt (pullback F.X B) R := (hN.var F.var hB.1).2.2.1 R hRB
  have hps := hMonomialBoundOnBlowup K 0 F hsc Ib Vb m B w.1 R hl hm hB w.2 hR c hBp
  refine ⟨⟨?_, ?_⟩, hRB, hgood⟩
  · exact isMonomiallyBoundedAt_of_isMonomiallyBoundedOn (s := ⟨B, hB⟩) hY.1 (hMonomialBoundOnBlowup K 0 F hsc Ib Vb m s.1 w.1 R hl hm s.2 w.2 hR c hsp)
  · exact down B hB (hBB K 0 F hsc Ib Vb m B w.1 hl hm hB w.2 hwb hps)

theorem exists_leaf_equiv_goodCenter (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hM3 : MonomialHullIsCoherentMonomial Λ)
    (hPQ : PullbackIsAdmissibleIdeal Λ) (hLR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsSncLogResolution Λ tb) (hGB : MonomialBoundDescendsFromLogRegularBlowup Λ tb) (hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ tb) (hBB : MonomialBoundDescendsFromBlowup Λ tb)
    [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s : StableModel F) {J : IdealSheaf Λ K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hne : ∃ w : NormSphere F, IsMonomiallyBoundedAt s J w) :
    ∃ (I2 : IdealSheaf Λ K) (V2 : PointSpace Λ K) (hl : IsRegularInvariantOpenOfModel F I2 V2),
      (∀ w : NormSphere F, w.1 ∈ F.tube V2 → ∀ J', F.IsAdmissibleIdeal F.X J' → IsMonomiallyBoundedOn F V2 J' w.1 → IsMonomiallyBoundedAt s J' w) ∧
      (∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → ∃ R2 ∈ V2, w.1.IsCentredAt R2 ∧ IsPrincipalAt (pullback F.X J) R2 ∧ IsPrincipalAt (pullback F.X s.1) R2) ∧
      (∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → IdealGluing.IsMutuallyBoundedAt ⟨I2, hl.1⟩ s w ∧ IdealGluing.HasLogRegularPrincipalCenter ⟨I2, hl.1⟩ J w) := by
  obtain ⟨I1, I2, m1, V1, hl1, hm1, hl2, down1, cen⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.exists_leaf_monomial_logBlowup_of_principal hB hV hN hI hP hM hGO hTR hM3 hPQ hLR hGB hsc hπ s hJ hne
  have tube1 : ∀ w : NormSphere F, w.1 ∈ F.tube (normalizedBlowup V1 m1) → w.1 ∈ F.tube V1 := by
    rintro w ⟨h1, h2, R, hR, c⟩
    obtain ⟨R', hR', hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
    exact ⟨h1, h2, R', hR', Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c hd⟩
  have down2 : ∀ w : NormSphere F, w.1 ∈ F.tube (normalizedBlowup V1 m1) → ∀ J', F.IsAdmissibleIdeal F.X J' → IsMonomiallyBoundedOn F (normalizedBlowup V1 m1) J' w.1 →
      IsMonomiallyBoundedAt s J' w := fun w hw J' hJ' h =>
    down1 w (tube1 w hw) J' hJ' (hBB K 0 F hsc I1 V1 m1 J' w.1 hl1 hm1 hJ' w.2 (tube1 w hw) h)
  refine ⟨I2, normalizedBlowup V1 m1, hl2, down2, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨-, -, R2, hR2, -, c2, -, hJp, hsp⟩ := cen w hw
    exact ⟨R2, hR2, c2, hJp, hsp⟩
  · obtain ⟨R1, hR1, R2, hR2, c1, c2, -, hJp, hsp⟩ := cen w hw
    have hwb : w.1 ∈ F.tube V1 := ⟨w.2.1.1, w.2.1.2.1, R1, hR1, c1⟩
    obtain ⟨he, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.equiv_and_mem_goodLocus_of_isOpenIn_logBlowup hN hMonomialBoundOnBlowup hBB hsc hl1 hm1 hl2.1 hl2.2.1 (down1 w hwb) hwb hR2 c2
      (isLogRegular_of_isStrictNormalCrossingsPrincipal (hl2.2.2.2.2 R2 hR2)) hsp
    exact ⟨he, R2, hg, c2, hJp⟩

theorem equiv_and_goodCenter_of_logBlowup_isOpenIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ tb) (hBB : MonomialBoundDescendsFromBlowup Λ tb) [FaithfulSMul Λ K]
    {F : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) {s : StableModel F} {J I2 : IdealSheaf Λ K} {V2 : PointSpace Λ K} (hl2 : IsRegularInvariantOpenOfModel F I2 V2)
    (down2 : ∀ w : NormSphere F, w.1 ∈ F.tube V2 → ∀ J', F.IsAdmissibleIdeal F.X J' → IsMonomiallyBoundedOn F V2 J' w.1 → IsMonomiallyBoundedAt s J' w)
    (cen2 : ∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → ∃ R2 ∈ V2, w.1.IsCentredAt R2 ∧ IsPrincipalAt (pullback F.X J) R2 ∧
      IsPrincipalAt (pullback F.X s.1) R2)
    {mm : IdealSheaf Λ K} (hmm : IsInvariantMonomialIdeal F V2 mm) (hS : ∀ R ∈ normalizedBlowup V2 mm, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) {B : IdealSheaf Λ K}
    (hBq : F.IsAdmissibleIdeal F.X B) (hY : IsOpenSubspace (normalizedBlowup V2 mm) (normalizedBlowup F.X B)) :
    ∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → IdealGluing.IsMutuallyBoundedAt ⟨B, hBq⟩ s w ∧ IdealGluing.HasLogRegularPrincipalCenter ⟨B, hBq⟩ J w ∧
      ∃ R3 ∈ normalizedBlowup V2 mm, w.1.IsCentredAt R3 ∧ IsPrincipalAt (pullback F.X J) R3 := by
  intro w hw
  obtain ⟨R2, hR2, c2, hJp, hsp⟩ := cen2 w hw
  have hW2 : F.IsBlowupModel (normalizedBlowup F.X I2) := ⟨I2, hl2.1, rfl⟩
  have hV2v := (isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen Λ hV hN hl2).2.2
  obtain ⟨R3, hCentreMemBlowup, c3, hd3⟩ := exists_isCentredAt_normalizedBlowup_dominates hB hV hN hP hM hW2 hl2.2.1 hmm.1
    (MonomialBoundedness.isCosupportedIn_of_isMonomialIdealAt hV2v hmm.1 hmm.2.2) w.2.1 hR2 c2
  obtain ⟨Rx, hRx, hdx⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW2 (hl2.2.1.1 hR2)
  have hJ3 := isPrincipalAt_pullback_of_dominates hI hP F.var hRx hdx hd3 c2 c3 hJp
  have hs3 := isPrincipalAt_pullback_of_dominates hI hP F.var hRx hdx hd3 c2 c3 hsp
  have hwb : w.1 ∈ F.tube V2 := ⟨w.2.1.1, w.2.1.2.1, R2, hR2, c2⟩
  obtain ⟨he, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.equiv_and_mem_goodLocus_of_isOpenIn_logBlowup hN hMonomialBoundOnBlowup hBB hsc hl2 hmm hBq hY (down2 w hwb) hwb hCentreMemBlowup c3
    (isLogRegular_of_isStrictNormalCrossingsPrincipal (hS R3 hCentreMemBlowup)) hs3
  exact ⟨he, ⟨R3, hg, c3, hJ3⟩, R3, hCentreMemBlowup, c3, hJ3⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence

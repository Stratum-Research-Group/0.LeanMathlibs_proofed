import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u}
  [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_isStableAdmissibleIdeal_of_normalizedBlowup {V : PerfectCompleteValuation p O} {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ}
    {sb : Fin e → k} {t : Fin m → k} {φ : k →+* k} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'}
    (H : GeometricInputs k t) (C : FrameOverBaseHypotheses V red sb t φ F₀ N X') {s J s' : IdealSheaf k K'} {L : PointSpace k K'} (hs : IsStableAdmissibleIdeal V t (some N) X' s)
    (hs' : IsStableAdmissibleIdeal V t (some N) X' s') (hleaf : IsRegularInvariantOpenOfModel X'.F s' L)
    (hLeq : IsEquivariant V t (some N) X' L)
    (cenL : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ L, w.IsCentredAt R)
    (prinJ : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → IsSeenMonomiallyAt X'.F s J w → ∀ R ∈ L, w.IsCentredAt R →
      IsPrincipalAt (pullback X'.F.X J) R)
    (prinS : ∀ R ∈ L, IsPrincipalAt (pullback X'.F.X s) R)
    (ball : ∀ w ∈ X'.F.normSphere, w ∈ X'.F.tube L → ∀ J', X'.F.IsAdmissibleIdeal X'.F.X J' → IsMonomiallyBoundedOn X'.F L J' w → IsSeenMonomiallyAt X'.F s J' w)
    {mm : IdealSheaf k K'} (hmm : IsInvariantMonomialIdeal X'.F L mm) (hsncU : ∀ R ∈ normalizedBlowup L mm, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) :
    (∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ normalizedBlowup L mm, w.IsCentredAt R) ∧
    ∃ B₁ : IdealSheaf k K', IsStableAdmissibleIdeal V t (some N) X' B₁ ∧ ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → IsSeenMonomiallyAt X'.F s J w →
      IsSeenMonomiallyAt X'.F B₁ s w ∧ IsSeenMonomiallyAt X'.F s B₁ w ∧
      ∀ R ∈ normalizedBlowup L mm, w.IsCentredAt R → R ∈ blowupLogRegularLocus X'.F B₁ ∧ IsPrincipalAt (pullback X'.F.X J) R := by
  have hs'Q := hs'.1
  have hW' : X'.F.IsBlowupModel (normalizedBlowup X'.F.X s') := ⟨s', hs'Q, rfl⟩
  have hW'v : IsNormalVariety (normalizedBlowup X'.F.X s') := (H.model.var hW').1
  have hmmQ : X'.F.IsAdmissibleIdeal L mm := ⟨hmm.1, hmm.2.1, isCosupportedIn_of_isInvariantMonomialIdeal hmm hleaf.2.1.2⟩
  have cenU : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ normalizedBlowup L mm, w.IsCentredAt R := by
    intro w hw h
    obtain ⟨R, hR, c⟩ := cenL w hw h
    exact exists_isCenteredAt_mem_blowup_of_mem_tube H.base H.var H.normalizedBlowupProperties H.valuation_point H.model hW' hleaf.2.1 hmm.1 hmmQ.2.2
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt hw hR c)
  refine ⟨cenU, ?_⟩
  rcases (normalizedBlowup L mm).eq_empty_or_nonempty with hU0 | hUne
  · refine ⟨s, hs, fun w hw h1 _ => ?_⟩
    obtain ⟨R, hR, -⟩ := cenU w hw h1
    rw [hU0] at hR
    simp at hR
  have hUinv : X'.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup L mm) :=
    RegularLogBlowup.isCoveredByHomogeneousCharts_normalizedBlowup k H.nbl2.isVariety_normalizedBlowup H.var.openVar hs'Q hleaf.2.1 hleaf.2.2.2.1 hmmQ
  obtain ⟨I3, hI3Q, hUO⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k H.model H.normalizedBlowupProperties K' l X'.F s' L mm hs'Q hleaf.2.1
    hleaf.2.2.1 hleaf.2.2.2.1 hmmQ
  have hUeq : IsEquivariant V t (some N) X' (normalizedBlowup L mm) :=
    H.logBlowup_equivariant K K' p O V κ red e m sb t φ C.hB C.alg C.cy
      ⟨F₀, C.pp, C.boundaryContainsParameters, fun R hR => (C.base.2 R hR).2⟩ N l X' C.base C.big (normalizedBlowup X'.F.X s') L mm hW'
      hleaf.2.1 hleaf.2.2.2.1 hLeq hmm.1 hmm.2.1 hmm.2.2
      (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncU R hR))
  obtain ⟨B₁, hB₁, hUO'⟩ := H.ext K K' p O V κ red e m sb t φ C.hB C.alg C.cy C.card
    ⟨F₀, C.pp, C.boundaryContainsParameters, fun R hR => (C.base.2 R hR).2⟩ N l X' C.base C.big I3 _ hI3Q hUO
    hUne hUinv hUeq
  have hBlowupModel : X'.F.IsBlowupModel (normalizedBlowup X'.F.X B₁) := ⟨B₁, hB₁.1, rfl⟩
  have hWBv : IsNormalVariety (normalizedBlowup X'.F.X B₁) := (H.model.var hBlowupModel).1
  have prinU : ∀ {R R₂ : Subalgebra k K'} {I : IdealSheaf k K'}, R ∈ normalizedBlowup L mm → R₂ ∈ L → Dominates R R₂ →
      IsPrincipalAt (pullback X'.F.X I) R₂ → IsPrincipalAt (pullback X'.F.X I) R := by
    intro R R₂ I hR hR₂ hd hp
    obtain ⟨Rx, hRx, hdx⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hW' (hleaf.2.1.1 hR₂)
    exact RatioLevelIdeal.isPrincipalAt_pullback_of_dominates H.idls X'.F.var hRx (isLocalRing_of_mem_isNormalVariety H.base hW'v (hleaf.2.1.1 hR₂))
      (isLocalRing_of_mem_isNormalVariety H.base hWBv (hUO'.1 hR)) hdx hd hp
  refine ⟨B₁, hB₁, fun w hw h1 hJw => ?_⟩
  obtain ⟨R, hR, c⟩ := cenU w hw h1
  obtain ⟨R₂, hR₂, hd⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR
  have c₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c hd
  have hwT : w ∈ X'.F.tube L := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt hw hR₂ c₂
  have hpB : IsPrincipalAt (pullback X'.F.X B₁) R := (H.normalizedBlowupProperties.var X'.F.var hB₁.1.1).2.2.1 R (hUO'.1 hR)
  refine ⟨?_, ?_, fun R' hR' c' => ?_⟩
  · have := H.isPrincipalAt_of_isSeenMonomially K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') s' L mm s w R hleaf hmm
      hs.1 hw hR c (prinU hR hR₂ hd (prinS R₂ hR₂))
    exact (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono hUO'.1 this)
  · have h1 := H.isPrincipalAt_of_isSeenMonomially K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') s' L mm B₁ w R hleaf
      hmm hB₁.1 hw hR c hpB
    have h2 := H.isMonomiallyBoundedOn_of_normalizedBlowup K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') (normalizedBlowup X'.F.X s') L mm B₁ w
      hW' hleaf.2.1 hleaf.2.2.2.1
      (fun R hR => ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hleaf.2.2.2.2 R hR), (hleaf.2.2.2.2 R hR).2⟩)
      hmm.1 hmm.2.1 hmm.2.2 hB₁.1 hw hwT h1
    exact ball w hw hwT B₁ hB₁.1 h2
  · have e : R' = R := H.valuation_point.cen_uniq hWBv (hUO'.1 hR') (hUO'.1 hR) c' c
    subst e
    exact ⟨⟨hUO'.1 hR', Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncU R' hR')⟩,
      prinU hR' hR₂ hd (prinJ w hw h1 hJw R₂ hR₂ c₂)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry

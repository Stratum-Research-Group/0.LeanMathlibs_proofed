import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

structure GeometricInputs (k : Type u) [CommRing k] [IsLocalRing k] {mt : ℕ} (t : Fin mt → k) : Prop where
  base : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k
  var : VarietyProperties k
  idls : IdealSheafProperties k
  normalizedBlowupProperties : NormalizedBlowupProperties k
  nbl2 : NormalizedBlowupCalculus k
  valuation_point : ValuativePointProperties k
  goodPOpen : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalLocusOpen k t
  model : ModelProperties k
  mon3 : MonomialHullIsCoherentMonomial k
  pullbackIdealQuasiCoherent : PullbackIsAdmissibleIdeal k
  toric : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary k t
  logres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsSncLogResolution k t
  isPrincipalAt_of_isSeenMonomially : MonomialHullDescent.MonomialBoundOnBlowupOfPrincipal k t
  blowup_logRegular_ball : MonomialHullDescent.MonomialBoundDescendsFromLogRegularBlowup k t
  existsSncBlowupsDominatedPts : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t
  goodLoc : LogRegularLocusEquivariant k
  logBlowup_equivariant : LogBlowupEquivariant k
  ext : EquivariantOpenExtendsToStable k

theorem GeometricInputs.isMonomiallyBoundedOn_of_normalizedBlowup {k : Type u} [CommRing k] [IsLocalRing k] {mt : ℕ} {t : Fin mt → k} (H : GeometricInputs k t) (K : Type u) [Field K]
    [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (W V : PointSpace k K) (m J : IdealSheaf k K)
    (w : LocalSeminorm k K) (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (_ : F.G.IsCoveredByHomogeneousCharts V)
    (hg : ∀ R ∈ V, IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R) (hm : IsCoherentIdeal V m) (_ : F.G.IsHomogeneousIdeal V m)
    (hmM : ∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) (hJ : F.IsAdmissibleIdeal F.X J) (hwL : w ∈ F.normSphere) (hwV : w ∈ F.tube V)
    (hps : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsMonomiallyBoundedOn F (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup V m) J w) : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsMonomiallyBoundedOn F V J w :=
  H.blowup_logRegular_ball K j F hsc W V m J w hW hVW (fun R hR => hg R hR) hm hmM hJ hwL hwV hps

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u}
  [CommRing O] [CharP O p] [PerfectRing O p]

structure FrameOverBaseHypotheses (V : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] (red : k →+* κ) {e m : ℕ} (sb : Fin e → k)
    (t : Fin m → k) (φ : k →+* k) (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') : Prop where
  hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ
  alg : MonicPolynomialsHaveRoots V
  cy : UntiltFieldIsValued V
  card : Cardinal.mk k < Cardinal.mk (ResClasses V)
  pp : F₀.p = p
  boundaryContainsParameters : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₀ t
  base : IsBase F₀ (some N)
  big : TubeCoveredByUntiltPoints V t X'.F

theorem exists_isRegularInvariantOpenOfModel_of_isStable {V : PerfectCompleteValuation p O} {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ}
    {sb : Fin e → k} {t : Fin m → k} {φ : k →+* k} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'}
    (H : GeometricInputs k t) (C : FrameOverBaseHypotheses V red sb t φ F₀ N X') {s J : IdealSheaf k K'} (hs : IsStableAdmissibleIdeal V t (some N) X' s) (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) :
    (∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → False) ∨
    ∃ (s' : IdealSheaf k K') (L : PointSpace k K'), IsStableAdmissibleIdeal V t (some N) X' s' ∧ IsRegularInvariantOpenOfModel X'.F s' L ∧
      IsEquivariant V t (some N) X' L ∧
      (∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ L, w.IsCentredAt R) ∧
      (∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → IsSeenMonomiallyAt X'.F s J w → ∀ R ∈ L, w.IsCentredAt R →
        IsPrincipalAt (pullback X'.F.X J) R) ∧
      (∀ R ∈ L, IsPrincipalAt (pullback X'.F.X s) R) ∧
      (∀ w ∈ X'.F.normSphere, w ∈ X'.F.tube L → ∀ J', X'.F.IsAdmissibleIdeal X'.F.X J' → IsMonomiallyBoundedOn X'.F L J' w → IsSeenMonomiallyAt X'.F s J' w) ∧
      (∀ w ∈ X'.F.normSphere, ∀ R ∈ L, w.IsCentredAt R → ∀ J', X'.F.IsAdmissibleIdeal X'.F.X J' → IsPrincipalAt (pullback X'.F.X J') R →
        IsMonomiallyBoundedOn X'.F L J' w) := by
  have hsQ : X'.F.IsAdmissibleIdeal X'.F.X s := hs.1
  have hWs : X'.F.IsBlowupModel (normalizedBlowup X'.F.X s) := ⟨s, hsQ, rfl⟩
  have hWsv : IsNormalVariety (normalizedBlowup X'.F.X s) := (H.model.var hWs).1
  have hsnc : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R := fun R hR => (C.base.2 R hR).2
  obtain ⟨hGinv, hGeq⟩ := H.goodLoc K K' p O V κ red e m sb t φ C.hB C.alg C.cy ⟨F₀, C.pp, C.boundaryContainsParameters, hsnc⟩ N l X' C.base C.big s hs
  have hGo : IsOpenSubspace (blowupLogRegularLocus X'.F s) (normalizedBlowup X'.F.X s) := by
    have e : blowupLogRegularLocus X'.F s = {R ∈ normalizedBlowup X'.F.X s | IsLogRegularPrincipal (pullback X'.F.X X'.F.π) R} := by
      ext R
      exact ⟨fun h => ⟨h.1, h.2, (pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc X' hWs h.1).1⟩,
        fun h => ⟨h.1, h.2.1⟩⟩
    rw [e]; exact H.goodPOpen K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') _ hWs
  have cenG : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ blowupLogRegularLocus X'.F s, w.IsCentredAt R := by
    rintro w - ⟨R, hR, c, -⟩; exact ⟨R, hR, c⟩
  rcases (blowupLogRegularLocus X'.F s).eq_empty_or_nonempty with hG0 | hGne
  · left; intro w hw h; obtain ⟨R, hR, -⟩ := cenG w hw h; rw [hG0] at hR; exact hR
  have hπG : ∀ R ∈ blowupLogRegularLocus X'.F s, IsPrincipalAt (pullback X'.F.X X'.F.π) R ∧
      IsMonomialIdealAt (pullback X'.F.X X'.F.π) (pullback X'.F.X X'.F.π) R :=
    fun R hR => pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc X' hWs hR.1
  obtain ⟨m₁, hm₁I, hm₁mono, hsncV, -, hm₁inv⟩ := H.toric K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') (normalizedBlowup X'.F.X s) (blowupLogRegularLocus X'.F s) hWs hGo
    (fun R hR => ⟨hR.2, (hπG R hR).1⟩)
  have hm₁M : IsInvariantMonomialIdeal X'.F (blowupLogRegularLocus X'.F s) m₁ := ⟨hm₁I, hm₁inv hGinv, hm₁mono⟩
  have hm₁Q : X'.F.IsAdmissibleIdeal (blowupLogRegularLocus X'.F s) m₁ := ⟨hm₁I, hm₁inv hGinv, isCosupportedIn_of_isInvariantMonomialIdeal hm₁M hGo.2⟩
  obtain ⟨I1, hI1Q, hVsO⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k H.model H.normalizedBlowupProperties K' l X'.F s _ m₁ hsQ hGo hGne hGinv hm₁Q
  have hW1 : X'.F.IsBlowupModel (normalizedBlowup X'.F.X I1) := ⟨I1, hI1Q, rfl⟩
  have hVsinv : X'.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) :=
    RegularLogBlowup.isCoveredByHomogeneousCharts_normalizedBlowup k H.nbl2.isVariety_normalizedBlowup H.var.openVar hsQ hGo hGinv hm₁Q
  have cenVs : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ normalizedBlowup (blowupLogRegularLocus X'.F s) m₁, w.IsCentredAt R := by
    intro w hw h
    obtain ⟨R, hR, c⟩ := cenG w hw h
    exact exists_isCenteredAt_mem_blowup_of_mem_tube H.base H.var H.normalizedBlowupProperties H.valuation_point H.model hWs hGo hm₁I hm₁Q.2.2 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt hw hR c)
  rcases (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁).eq_empty_or_nonempty with hV0 | hVne
  · left; intro w hw h; obtain ⟨R, hR, -⟩ := cenVs w hw h; rw [hV0] at hR; exact hR
  have hleafV : IsRegularInvariantOpenOfModel X'.F I1 (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) := ⟨hI1Q, hVsO, hVne, hVsinv, hsncV⟩
  have hVseq : IsEquivariant V t (some N) X' (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) :=
    H.logBlowup_equivariant K K' p O V κ red e m sb t φ C.hB C.alg C.cy ⟨F₀, C.pp, C.boundaryContainsParameters, hsnc⟩ N l X' C.base C.big (normalizedBlowup X'.F.X s) _ m₁ hWs hGo hGinv hGeq
      hm₁I (hm₁inv hGinv) hm₁mono (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncV R hR))
  obtain ⟨hHQ, hHM⟩ := isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull k H.mon3 H.pullbackIdealQuasiCoherent hleafV hJ
  have hπVs : ∀ R ∈ normalizedBlowup (blowupLogRegularLocus X'.F s) m₁, IsMonomialIdealAt (pullback X'.F.X X'.F.π) (pullback X'.F.X X'.F.π) R :=
    fun R hR => (pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc X' hW1 (hVsO.1 hR)).2
  obtain ⟨m', hm'I, hm'mono, hL1, hL2, -, hm'inv⟩ := H.logres K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') (normalizedBlowup X'.F.X I1) _ (monomialHullPullback X'.F J) hW1
    hVsO (fun R hR => (hsncV R hR).1) hHQ.1 hHM.2.2
  have hm'M : IsInvariantMonomialIdeal X'.F (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m' := ⟨hm'I, hm'inv hVsinv hHQ.2.1, hm'mono⟩
  have hm'Q : X'.F.IsAdmissibleIdeal (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m' := ⟨hm'I, hm'M.2.1, isCosupportedIn_of_isInvariantMonomialIdeal hm'M hVsO.2⟩
  obtain ⟨I2, hI2Q, hLO⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k H.model H.normalizedBlowupProperties K' l X'.F I1 _ m' hI1Q hVsO hVne hVsinv hm'Q
  have hsncL : ∀ R ∈ normalizedBlowup (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m', IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R :=
    fun R hR => ⟨(hL1 R hR).1, hL2 hπVs R hR⟩
  have hLinv : X'.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m') :=
    RegularLogBlowup.isCoveredByHomogeneousCharts_normalizedBlowup k H.nbl2.isVariety_normalizedBlowup H.var.openVar hI1Q hVsO hVsinv hm'Q
  have cenL : ∀ w ∈ X'.F.normSphere, IsSeenMonomiallyAt X'.F s unitIdeal w → ∃ R ∈ normalizedBlowup (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m', w.IsCentredAt R := by
    intro w hw h
    obtain ⟨R, hR, c⟩ := cenVs w hw h
    exact exists_isCenteredAt_mem_blowup_of_mem_tube H.base H.var H.normalizedBlowupProperties H.valuation_point H.model hW1 hVsO hm'I hm'Q.2.2 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_isCenteredAt hw hR c)
  rcases (normalizedBlowup (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m').eq_empty_or_nonempty with hL0 | hLne
  · left; intro w hw h; obtain ⟨R, hR, -⟩ := cenL w hw h; rw [hL0] at hR; exact hR
  have hLeq : IsEquivariant V t (some N) X' (normalizedBlowup (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) m') :=
    H.logBlowup_equivariant K K' p O V κ red e m sb t φ C.hB C.alg C.cy ⟨F₀, C.pp, C.boundaryContainsParameters, hsnc⟩ N l X' C.base C.big (normalizedBlowup X'.F.X I1) _ m' hW1 hVsO hVsinv
      hVseq hm'I hm'M.2.1 hm'mono (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncL R hR))
  obtain ⟨s', hs', hLO'⟩ := H.ext K K' p O V κ red e m sb t φ C.hB C.alg C.cy C.card ⟨F₀, C.pp, C.boundaryContainsParameters, hsnc⟩ N l X' C.base C.big I2 _ hI2Q hLO
    hLne hLinv hLeq
  right
  refine ⟨s', _, hs', ⟨hs'.1, hLO', hLne, hLinv, hsncL⟩, hLeq, cenL, ?_, ?_, ?_, ?_⟩
  · intro w hw _ hJw R₂ hR₂ c₂
    obtain ⟨R₀, hR₀G, c₀, hT⟩ := hJw
    obtain ⟨R₁, hR₁, hd₂⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR₂
    have c₁ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c₂ hd₂
    obtain ⟨R₀', hR₀', hd₁⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR₁
    have e := H.valuation_point.cen_uniq hWsv hR₀'.1 hR₀G.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c₁ hd₁) c₀
    subst e
    obtain ⟨Rx, hRx, hdx⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hWs hR₀G.1
    have hT1 := exists_boundaryMonoid_generators_of_dominates H.idls H.valuation_point hRx hdx hd₁ c₁ hT
    have hpsv : IsMonomiallyBoundedOn X'.F (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) J w := ⟨R₁, hR₁, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncV R₁ hR₁), c₁, hT1⟩
    exact principal_pullback_of_principal_pullback_hull H.var H.idls H.normalizedBlowupProperties H.valuation_point H.model H.mon3 H.pullbackIdealQuasiCoherent hleafV hJ hw hpsv c₂ ⟨R₁, hR₁, hd₂⟩
      (hL1 R₂ hR₂).2
  · intro R₂ hR₂
    obtain ⟨R₁, hR₁, hd₂⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR₂
    obtain ⟨R₀, hR₀, hd₁⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR₁
    obtain ⟨Rx, hRx, hdx⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hWs hR₀.1
    have hp0 : IsPrincipalAt (pullback X'.F.X s) R₀ := (H.normalizedBlowupProperties.var X'.F.var hsQ.1).2.2.1 R₀ hR₀.1
    exact RatioLevelIdeal.isPrincipalAt_pullback_of_dominates H.idls X'.F.var hRx (isLocalRing_of_mem_isNormalVariety H.base hWsv hR₀.1)
      (isLocalRing_of_mem_isNormalVariety H.base (H.model.var ⟨I2, hI2Q, rfl⟩).1 (hLO.1 hR₂)) hdx (dominates_trans hd₂ hd₁) hp0
  · intro w hw hwT J' hJ' hps
    have hwVs : w ∈ X'.F.tube (normalizedBlowup (blowupLogRegularLocus X'.F s) m₁) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_dominates hwT (fun R hR => PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR)
    have hwG : w ∈ X'.F.tube (blowupLogRegularLocus X'.F s) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.mem_tube_of_dominates hwVs (fun R hR => PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup hR)
    have h1 := H.isMonomiallyBoundedOn_of_normalizedBlowup K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') (normalizedBlowup X'.F.X I1) _ m' J' w hW1 hVsO hVsinv
      (fun R hR => ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.PrincipalizationHypotheses.isLogRegular_of_isStrictNormalCrossingsPrincipal (hsncV R hR), (pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc X' hW1 (hVsO.1 hR)).1⟩)
      hm'I hm'M.2.1 hm'mono hJ' hw hwVs hps
    have h2 := H.isMonomiallyBoundedOn_of_normalizedBlowup K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') (normalizedBlowup X'.F.X s) _ m₁ J' w hWs hGo hGinv (fun R hR => ⟨hR.2, (hπG R hR).1⟩)
      hm₁I (hm₁inv hGinv) hm₁mono hJ' hw hwG h1
    exact (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono (by intro R hR; exact hR.1) h2)
  · intro w hw R hR c J' hJ' hp
    exact H.isPrincipalAt_of_isSeenMonomially K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base C.boundaryContainsParameters X') I1 _ m' J' w R hleafV hm'M hJ' hw hR c hp

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NormalizedBlowupMonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncLogResolutionReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialBoundDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryPullbackPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility Set
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {n : ℕ} (tb : Fin n → Λ)

theorem isSeenMonomiallyAt_trans (hB : ChartAxioms Λ) (hId : IdealSheafProperties Λ) (hVr : VarietyProperties Λ) (hN : NormalizedBlowupProperties Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)
    (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ tb) (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup Λ tb) (hGB : MonomialBoundDescendsFromLogRegularBlowup Λ tb) {j : ℕ}
    (F : EquivariantBoundaryVariety Λ K j) (hBoundaryContainsParameters : BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s t J : IdealSheaf Λ K} (hs : F.IsAdmissibleIdeal F.X s)
    (ht : F.IsAdmissibleIdeal F.X t) (hJQ : F.IsAdmissibleIdeal F.X J) {w : LocalSeminorm Λ K} (hw : w ∈ F.normSphere) (hts : IsSeenMonomiallyAt F t s w)
    (hsJ : IsSeenMonomiallyAt F s J w) : IsSeenMonomiallyAt F t J w := by
  classical
  obtain ⟨R, ⟨hRn, hRg⟩, hcR, T, hTM, hcov, hv⟩ := hts
  have hRn' := hRn
  obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := hRn'
  have hTne := nonempty_of_pullback_subset_spanIn hP hM F hs hw hR1 hd1 hcR hcov
  have hWm : F.IsBlowupModel (normalizedBlowup F.X t) := ⟨t, ht, rfl⟩
  have hRpt : IsChartPoint R := by
    obtain ⟨⟨⟨S, -, -, hSc, hWS⟩, -⟩, -⟩ := hM.var hWm
    have hRn2 := hRn
    rw [hWS] at hRn2
    simp only [Set.mem_iUnion] at hRn2
    obtain ⟨A, hAS, hRA⟩ := hRn2
    exact ⟨A, hSc A hAS, hRA⟩
  have hPSR : IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R :=
    Or.inl (exists_pullback_eq_spanIn_singleton_of_dominates hId F hπ hR1 (hB.pt hRpt).1 hd1)
  obtain ⟨A, R'', hA, hRA, hAW, hAg, hTmono, hJ, hJm, hR''n, -, hc'', t₀, ht₀, hTt₀⟩ :=
    exists_chart_normalizedBlowup_monomial_principal_centered tb hB hVr hId hN hP hM hGN F hBoundaryContainsParameters hWm hRn hRg hPSR hw.1 hcR hTM hTne
  have hVv : IsNormalVariety (spec A) := hVr.spec_var hA
  have hVW : IsOpenSubspace (spec A) (normalizedBlowup F.X t) := ⟨hAW, fun R' h => ⟨A, hA, h, subset_rfl⟩⟩
  have hR''n' := hR''n
  obtain ⟨R0, hR0V, jj, hjj, hjj0, B, hBdef, hR''B, hd0⟩ := hR''n'
  have hR0R : R0 = R := hP.cen_uniq hVv hR0V hRA (EmptyNormSphere.isCentredAt_of_dominates hc'' hd0) hcR
  have hdR : Dominates R'' R := hR0R ▸ hd0
  have hGPV : ∀ R' ∈ spec A, IsLogRegularPrincipal (pullback F.X F.π) R' := by
    intro R' hR'
    obtain ⟨Rx, hRx, -, -, -, -, -, -, hdx⟩ := hAW hR'
    exact ⟨hAg R' hR', exists_pullback_eq_spanIn_singleton_of_dominates hId F hπ hRx (hB.pt ⟨A, hA, hR'⟩).1 hdx⟩
  have hGP'' := hLG K j F hBoundaryContainsParameters (normalizedBlowup F.X t) (spec A) (fun R' => spanIn R' ↑T) hWm hVW hGPV hJ hJm R'' hR''n
  have hd1'' : Dominates R'' R1 := dominates_trans hdR hd1
  have ht₀m : t₀ ∈ boundaryMonoid (pullback F.X F.π) R'' := mem_boundaryMonoid_of_dominates hP F hc'' hR1 hd1 hcR hdR (hTM ht₀)
  have hcov'' : pullback F.X s R'' ⊆ spanIn R'' {t₀} :=
    subset_trans (pullback_subset_spanIn_of_dominates hP F hc'' hR1 hd1 hcR hdR hcov) (NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl hTt₀)
  have hpr : IsPrincipalAt (pullback F.X s) R'' :=
    isPrincipalAt_pullback_of_subset_spanIn_singleton hP hM F hs hw hc'' hR1 hd1'' ht₀m.1 hcov'' (hv t₀ ht₀)
  have hW'v : IsNormalVariety (normalizedBlowup (spec A) (fun R' => spanIn R' ↑T)) := (hN.var hVv hJ).1
  obtain ⟨Rs, hRs, hcs, T', hT', hcov', hv'⟩ := hsJ
  have hdom : Dominates R'' Rs := dominates_of_isPrincipalAt_pullback hP hM F hs hw hRs.1 hcs hW'v hR''n hR1 hd1'' hc'' hpr
  obtain ⟨Rs1, hRs1, -, -, -, -, -, -, hds⟩ := hRs.1
  have hwV : w ∈ F.tube (spec A) := ⟨hw.1.1, hw.1.2.1, R, hRA, hcR⟩
  obtain ⟨R4, hR4V, hR4g, hc4, T4, hT4, hcov4, hv4⟩ :=
    hGB K j F hBoundaryContainsParameters (normalizedBlowup F.X t) (spec A) (fun R' => spanIn R' ↑T) J w hWm hVW hGPV hJ hJm hJQ hw hwV
      ⟨R'', hR''n, hGP''.1, hc'', T', fun m hm => mem_boundaryMonoid_of_dominates hP F hc'' hRs1 hds hcs hdom (hT' hm),
        pullback_subset_spanIn_of_dominates hP F hc'' hRs1 hds hcs hdom hcov', hv'⟩
  exact ⟨R4, ⟨hAW hR4V, hR4g⟩, hc4, T4, hT4, hcov4, hv4⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem seenMonomiallyTrans_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) (hLogRegBlowupPoint : LogRegularPrincipalOfNormalizedBlowup Λ t)
    (hMin : ExistsMinimalMonomialExpansion Λ t) (hCM : ContractMonomialSpanOfBlowup Λ t) : SeenMonomiallyTransOfContainsParameters Λ t :=
  fun _ _ _ _ _ F hBoundaryContainsParameters hπ _ _ _ hs ht hJ _ hw hts hsJ =>
    MonomialPrincipalization.isSeenMonomiallyAt_trans t (chartAxioms_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hGN hLogRegBlowupPoint
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularBlowupDescent.monomialBoundDescendsFromLogRegularBlowup_of_persists Λ t (varietyProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB).pullbackIdealQuasiCoherent hMin
        (minimalExpansionPersists_of_contractMonomialSpanOfBlowup t hCM)) F hBoundaryContainsParameters hπ hs ht hJ hw hts hsJ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization

import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PrincipalRegularLogBlowup
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

universe u

section

variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

theorem commonCenterTransfersToDominatingLogBlowup_of_invariantInter (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hp : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) (hLC : ExistsNormalizedBlowupCompEq Λ t) (hMonomialExt : MonomialIdealExtendsFromOpen Λ t) (hII : InvariantInter Λ) : CommonCenterTransfersToDominatingLogBlowup Λ t := by
  intro K _ _ _ j F hsc I₀ I₁ V₀ V₁ Y₀ Y₁ Y hl0 hl1 hr0 hr1 hrY hdom
  by_cases hCne : (Y₀ ∩ Y₁).Nonempty
  swap
  · exact ⟨Y₁, hr1, fun w _ _ _ ⟨R, hR, _⟩ => (hCne ⟨R, hR⟩).elim⟩
  obtain ⟨m₀, hm₀, rfl, -⟩ := hr0
  obtain ⟨mm, hmm, rfl, hsY⟩ := hrY
  have hr1' := hr1
  obtain ⟨m₁, hm₁, rfl, -⟩ := hr1'
  have hV0 := isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl0
  have hV1 := isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl1
  have hq0 := isAdmissibleIdeal_of_isInvariantMonomialIdeal hVa hI hV0 hm₀
  have hq1 := isAdmissibleIdeal_of_isInvariantMonomialIdeal hVa hI hV1 hm₁
  have hqY := isAdmissibleIdeal_of_isInvariantMonomialIdeal hVa hI hV0 hmm
  obtain ⟨hCo0, hCo1, hCinv⟩ := blowupIntersectionIsCommonOpen_of_invariantInter Λ hN2.isVariety_normalizedBlowup hVa.openVar hII K j F I₀ I₁ V₀ V₁ m₀ m₁ hl0.1
    hl0.2.1 hl0.2.2.2.1 hq0 hl1.1 hl1.2.1 hl1.2.2.2.1 hq1
  have hY0v := (hN.var hV0 hm₀.1).1
  have hCv : IsNormalVariety (normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁) := hVa.openVar K _ _ hY0v hCo0 hCne
  have hCV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁) V₀ := fun R hR => Domination.exists_mem_dominates_of_mem_normalizedBlowup hR.1
  have hZC : ∀ R₂ ∈ normalizedBlowup V₀ mm, ∀ R, IsLocalSubalgebra R → Dominates R R₂ →
      (∃ Rc ∈ normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁, Dominates R Rc) → ∃ Rc ∈ normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁, Dominates R₂ Rc := by
    rintro R₂ hR₂ R hR d ⟨Rc, hRc, dc⟩
    obtain ⟨R₄, hR₄, d4⟩ := hdom R₂ hR₂
    have e : R₄ = Rc := eq_of_dominates_of_isNormalVariety hVa hY0v hR₄ hRc.1 hR (dominates_trans d d4) dc
    exact ⟨Rc, hRc, e ▸ d4⟩
  have hres := MonomialPrincipalization.normalizedBlowup_restrict_eq_normalizedBlowup_pullback hb hVa hI hN hN2 hV0 hCv hCV hmm.1 hZC
  have hpi := hI.pull_idl hV0 (Domination.isOpenSubspace_self hVa hCv) hCV hmm.1
  have hqinv : F.G.IsHomogeneousIdeal (normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁) (pullback V₀ mm) := hpi.2.2 F.G hl0.2.2.2.1 hCinv hmm.2.1
  have hqm : ∀ R ∈ normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁, IsMonomialIdealAt (pullback F.X F.π) (pullback V₀ mm) R := by
    intro R hR
    obtain ⟨Rv, hRv, d⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR.1
    obtain ⟨Rx, hRx, dx⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup (hl0.2.1.1 hRv)
    exact isMonomialIdealAt_pullback_of_dominates hb hVa hI F.var hV0 hRv ⟨Rx, hRx, dx⟩ (isLocalSubalgebra_of_mem hb hVa hCv hR) d (hmm.2.2 Rv hRv)
  have hqsnc : ∀ R ∈ normalizedBlowup (normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁) (pullback V₀ mm), IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := by
    rw [← hres]
    exact fun R hR => hsY R hR.1
  obtain ⟨Y', hY', hsub⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_isRegularLogBlowup_normalizedBlowup_subset hM hVa hI hN hN2 hLC hMonomialExt hsc hl1 hr1 hCo1 hCne hCinv hpi.1
    hqinv hqm hqsnc
  refine ⟨Y', hY', fun w _ h0 _ ⟨R, hR, c⟩ => ?_⟩
  obtain ⟨R', hR', c'⟩ := exists_mem_normalizedBlowup_isCentredAt hM hN hp hl0 hqY h0
  obtain ⟨R₄, hR₄, d4⟩ := hdom R' hR'
  have e : R₄ = R := hp.cen_uniq hY0v hR₄ hR.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization.isCentredAt_of_dominates c' d4) c
  subst e
  have hmem : R' ∈ {R'' ∈ normalizedBlowup V₀ mm | ∃ R ∈ normalizedBlowup V₀ m₀ ∩ normalizedBlowup V₁ m₁, Dominates R'' R} := ⟨hR', R₄, hR, d4⟩
  rw [hres] at hmem
  exact ⟨R', ⟨hR', hsub hmem⟩, c'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs

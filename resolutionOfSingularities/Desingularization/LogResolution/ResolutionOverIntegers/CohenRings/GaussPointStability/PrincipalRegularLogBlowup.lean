import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogRegularPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

universe u

section

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {m : ℕ} {t : Fin m → k}

theorem exists_monomial_normalizedBlowup_isPrincipalAt_of_snc (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hLR : ExistsSncLogResolution k t) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : BoundaryContainsParameters F t)
    {W S : PointSpace k K} (hW : F.IsBlowupModel W) (hSo : IsOpenSubspace S W) (hs : ∀ R ∈ S, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (hSinv : F.G.IsCoveredByHomogeneousCharts S) {c : IdealSheaf k K} (hc : IsCoherentIdeal S c) (hcinv : F.G.IsHomogeneousIdeal S c)
    (hcm : ∀ R ∈ S, IsMonomialIdealAt (pullback F.X F.π) c R) :
    ∃ m', IsCoherentIdeal S m' ∧ (∀ R ∈ S, IsMonomialIdealAt (pullback F.X F.π) m' R) ∧ F.G.IsHomogeneousIdeal S m' ∧
      ∀ R' ∈ normalizedBlowup S m', IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R' ∧ IsPrincipalAt (pullback S c) R' := by
  obtain ⟨m', h1, h2, h3, h4, -, h6⟩ := hLR K j F hsc W S c hW hSo (fun R hR => (hs R hR).1) hc hcm
  refine ⟨m', h1, h2, h6 hSinv hcinv, ?_⟩
  intro R hR
  exact ⟨⟨(h3 R hR).1, h4 (MonomialPrincipalization.isMonomialIdealAt_boundaryIdeal_of_isBlowupModel hM hVa hI hW hSo hs) R hR⟩, (h3 R hR).2⟩

theorem exists_isRegularLogBlowup_isPrincipalAt_of_monomial (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hLR : ExistsSncLogResolution k t) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : BoundaryContainsParameters F t)
    {I : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) {c : IdealSheaf k K} (hc : IsInvariantMonomialIdeal F V c) :
    ∃ S', IsRegularLogBlowup F V S' ∧ ∀ R ∈ S', IsPrincipalAt (pullback V c) R := by
  obtain ⟨m', h1, h2, h3, h4⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_monomial_normalizedBlowup_isPrincipalAt_of_snc hM hVa hI hLR hsc (W := normalizedBlowup F.X I) ⟨I, hl.1, rfl⟩ hl.2.1
    hl.2.2.2.2 hl.2.2.2.1 hc.1 hc.2.1 hc.2.2
  exact ⟨normalizedBlowup V m', ⟨m', ⟨h1, h3, h2⟩, rfl, fun R hR => (h4 R hR).1⟩, fun R hR => (h4 R hR).2⟩

theorem exists_isRegularLogBlowup_dominatesSpace_isPrincipalAt (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hLR : ExistsSncLogResolution k t)
    (hLC : ExistsNormalizedBlowupCompEq k t) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : BoundaryContainsParameters F t) {I : IdealSheaf k K} {V S : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V)
    (hS : IsRegularLogBlowup F V S) {c : IdealSheaf k K} (hc : IsCoherentIdeal S c) (hcinv : F.G.IsHomogeneousIdeal S c)
    (hcm : ∀ R ∈ S, IsMonomialIdealAt (pullback F.X F.π) c R) :
    ∃ S', IsRegularLogBlowup F V S' ∧ DominatesSpace S' S ∧ ∀ R ∈ S', IsPrincipalAt (pullback S c) R := by
  obtain ⟨r, hr, rfl, hs⟩ := hS
  obtain ⟨⟨I', hI', hSo⟩, hSinv, -⟩ := MonomialPrincipalization.isOpenSubspace_normalizedBlowup_of_isInvariantMonomialIdeal hM hVa hI hN hN2 hl hr
  obtain ⟨m', h1, h2, h3, h4⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.exists_monomial_normalizedBlowup_isPrincipalAt_of_snc hM hVa hI hLR hsc ⟨I', hI', rfl⟩ hSo hs hSinv hc hcinv hcm
  obtain ⟨m'', g1, g2, geq, g4⟩ := hLC K j F hsc (normalizedBlowup F.X I) V r m' ⟨I, hl.1, rfl⟩ hl.2.1
    (fun R hR => (hl.2.2.2.2 R hR).1) hr.1 hr.2.2 h1 h2
  refine ⟨normalizedBlowup V m'', ⟨m'', ⟨g1, g4 hl.2.2.2.1 hr.2.1 h3, g2⟩, rfl, ?_⟩, ?_, ?_⟩ <;> rw [geq]
  · exact fun R hR => (h4 R hR).1
  · exact fun R hR => Domination.exists_mem_dominates_of_mem_normalizedBlowup hR
  · exact fun R hR => (h4 R hR).2

theorem exists_isRegularLogBlowup_normalizedBlowup_subset (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hLC : ExistsNormalizedBlowupCompEq k t)
    (hMonomialExt : MonomialIdealExtendsFromOpen k t) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (hsc : BoundaryContainsParameters F t) {I : IdealSheaf k K} {V S C : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V)
    (hS : IsRegularLogBlowup F V S) (hCo : IsOpenSubspace C S) (hCne : C.Nonempty) (hCinv : F.G.IsCoveredByHomogeneousCharts C) {q : IdealSheaf k K}
    (hq : IsCoherentIdeal C q) (hqinv : F.G.IsHomogeneousIdeal C q) (hqm : ∀ R ∈ C, IsMonomialIdealAt (pullback F.X F.π) q R)
    (hqs : ∀ R ∈ normalizedBlowup C q, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) : ∃ S', IsRegularLogBlowup F V S' ∧ normalizedBlowup C q ⊆ S' := by
  obtain ⟨r, hr, rfl, hs⟩ := hS
  obtain ⟨⟨I', hI', hSo⟩, hSinv, -⟩ := MonomialPrincipalization.isOpenSubspace_normalizedBlowup_of_isInvariantMonomialIdeal hM hVa hI hN hN2 hl hr
  let σ : SncModelStructure F := ⟨normalizedBlowup F.X I', normalizedBlowup V r, ⟨I', hI', rfl⟩, hSo, hCne.mono hCo.1, hSinv, hs⟩
  obtain ⟨m, hm, hminv, hmm, hmsnc, heq⟩ := hMonomialExt K j F hsc σ C q hCo hCne hCinv hq hqinv hqm hqs
  obtain ⟨m'', g1, g2, geq, g4⟩ := hLC K j F hsc (normalizedBlowup F.X I) V r m ⟨I, hl.1, rfl⟩ hl.2.1
    (fun R hR => (hl.2.2.2.2 R hR).1) hr.1 hr.2.2 hm hmm
  refine ⟨normalizedBlowup V m'', ⟨m'', ⟨g1, g4 hl.2.2.2.1 hr.2.1 hminv, g2⟩, rfl, ?_⟩, ?_⟩
  · rw [geq]
    exact hmsnc
  · intro R hR
    rw [← heq] at hR
    rw [geq]
    exact hR.1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs

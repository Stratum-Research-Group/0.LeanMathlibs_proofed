import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ConstantOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularBlowupDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

variable (k : Type u) [CommRing k] {mm : ℕ} (t : Fin mm → k)

theorem monomialBoundDescendsFromLogRegularBlowup_of_persists (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hPQ : PullbackIsAdmissibleIdeal k) (hMin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t)
    (hPer : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) : MonomialBoundDescendsFromLogRegularBlowup k t := by
  classical
  intro K _ _ _ j F hsc W V m J w hW hVW hgood hm hmM hJ hwL hwV hps
  obtain ⟨R', hR'N, -, cR', N, hNm, hJN, hNv⟩ := hps
  obtain ⟨-, -, R, hRV, cR⟩ := hwV
  have hW' := hW
  obtain ⟨I, hIQ, rfl⟩ := hW
  have hWv := hN.var F.var hIQ.1
  have hVv : IsNormalVariety V := hV.openVar K V _ hWv.1 hVW ⟨R, hRV⟩
  have hgs : IsGoodOverBase F.X F.π V :=
    ⟨F.var, F.idl, hVv, fun R₀ hR₀ => hWv.2.1.1 R₀ (hVW.1 hR₀), fun R₀ hR₀ => (hgood R₀ hR₀).1⟩
  have hd : Dominates R' R := dominates_of_isCentredAt_normalizedBlowup hP hVv hRV cR hR'N cR'
  have hJ0 : 0 ≤ idealNorm F.X J w := by
    obtain ⟨R0, hR0, c0⟩ := hwL.1.2.2
    exact (hP.norm_ops F.var hJ.1 hJ.1 ⟨R0, hR0, c0⟩).2.2.2.2.1
  obtain ⟨hJi, -, -⟩ := hPQ K j F _ V J hW' hVW hJ
  obtain ⟨S, hSf, hSR, -, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hVv hJi hRV
  have hNR' : (↑N : Set K) ⊆ R' := fun n hn => (hNm hn).1
  have hT : ∀ f ∈ S, ∃ T : Set K, T.Finite ∧ T ⊆ boundaryMonoid (pullback F.X F.π) R ∧ f ∈ spanIn R T ∧
      T ⊆ spanIn R' (↑N : Set K) := by
    intro f hf
    have hfR : f ∈ R := hSR hf
    obtain ⟨T, hTf, hTM, hfT, hTmin⟩ :=
      hMin K F.X F.π V F.p F.p_prime F.p_nonunit F.pπ hsc hgs R hRV (Or.inl (hgood R hRV).2) f hfR
    have hfJ : f ∈ pullback F.X J R := by
      rw [hS]; exact Submodule.subset_span hf
    exact ⟨T, hTf, hTM, hfT, hPer K F.X F.π V m F.p F.p_prime F.p_nonunit F.pπ hsc hgs hm hmM R hRV
      (Or.inl (hgood R hRV).2) f hfR T hTf hTM hfT hTmin R' hR'N hd.1 _ hNm (hJN (pullback_subset_pullback_of_dominates hd hfJ))⟩
  choose! Tf hTf using hT
  have hUf : (⋃ f ∈ S, Tf f).Finite := hSf.biUnion fun f hf => (hTf f hf).1
  refine ⟨R, hRV, (hgood R hRV).1, cR, hUf.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.Finite.coe_toFinset] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨f, hf, hx⟩ := hx
    exact (hTf f hf).2.1 hx
  · rw [hS, Set.Finite.coe_toFinset]
    show ((Submodule.span R S : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
    refine Submodule.span_le.2 fun f hf => ?_
    have h1 : f ∈ spanIn R (Tf f) := (hTf f hf).2.2.1
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := fun f => Tf f) hf) h1
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨f, hf, hx⟩ := hx
    exact toFun_le_of_mem_spanIn cR' hNR' hJ0 (fun n hn => hNv n (Finset.mem_coe.1 hn)) x ((hTf f hf).2.2.2 hx)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularBlowupDescent

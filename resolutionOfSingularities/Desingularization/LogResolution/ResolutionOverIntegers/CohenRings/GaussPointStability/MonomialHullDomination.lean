import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullDomination Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

variable (k : Type u) [CommRing k] {mm : ℕ} (t : Fin mm → k)

theorem monomialHullContainedInDominatingSpan_of_persists (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hMin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t) (hPer : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) :
    MonomialHullContainedInDominatingSpan k t := by
  intro K _ _ _ j F hsc W V m R R' C f N hW hVW hsnc hm hmM hR hC hR' hdom hf hN hfN
  obtain ⟨J, hJQ, rfl⟩ := hW
  have hWv := hNormalizedBlowupProperties.var F.var hJQ.1
  have hV : IsNormalVariety V := hVar.openVar K V _ hWv.1 hVW ⟨R, hR⟩
  have hgood : IsGoodOverBase F.X F.π V := by
    refine ⟨F.var, F.idl, hV, fun R₀ hR₀ => hWv.2.1.1 R₀ (hVW.1 hR₀), fun R₀ hR₀ => ?_⟩
    obtain ⟨C₀, -⟩ := hsnc R₀ hR₀
    exact ⟨C₀⟩
  obtain ⟨T, hTf, hTM, hfT, hTmin⟩ := hMin K F.X F.π V F.p F.p_prime F.p_nonunit F.pπ hsc hgood R hR (Or.inr (hsnc R hR)) f hf
  have hTSubsetSpan : T ⊆ spanIn R' N := hPer K F.X F.π V m F.p F.p_prime F.p_nonunit F.pπ hsc hgood hm hmM R hR (Or.inr (hsnc R hR)) f hf T hTf hTM
    hfT hTmin R' hR' hdom.1 N hN hfN
  let E : Set (Fin C.r → ℕ) :=
    {b | ∃ t ∈ T, ∃ a : Fin C.r → ℕ, ∃ u, IsUnitIn R u ∧ t = u * monomial C.boundaryEquation a ∧ a ≤ b}
  have hEup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E := fun b ⟨t, ht, a, u, hu, h, hab⟩ c hbc => ⟨t, ht, a, u, hu, h, hab.trans hbc⟩
  have hTSubsetMonomial : T ⊆ monomialIdeal R C.boundaryEquation E := by
    intro t ht
    obtain ⟨a, u, hu, hta⟩ := exists_eq_mul_monomial_of_mem_boundaryMonoid C hC (hTM ht)
    rw [hta]
    exact mul_mem_spanIn hu.1 (monomial_mem_monomialIdeal ⟨t, ht, a, u, hu, hta, le_rfl⟩)
  have hfE : f ∈ monomialIdeal R C.boundaryEquation E := spanIn_subset_of_subset_spanIn hTSubsetMonomial hfT
  have hEsub : monomialIdeal R C.boundaryEquation E ⊆ spanIn R T := monomialIdeal_subset_spanIn fun b ⟨t, ht, a, u, hu, htu, hab⟩ => by
    rw [monomial_eq_mul_monomial_sub C.boundaryEquation hab]
    have ha : monomial C.boundaryEquation a = u⁻¹ * t := by rw [htu, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    rw [ha, mul_comm, ← mul_assoc]
    exact mul_mem_spanIn (R.mul_mem (MonomialHull.monomial_mem C hC _) hu.2.2) (subset_spanIn R T ht)
  intro g hg
  have hgT : g ∈ spanIn R T := hEsub (monomialIdeal_mono (exponentUpperSet_subset_of_mem_monomialIdeal hEup hfE) hg)
  exact spanIn_subset_of_subset_spanIn hTSubsetSpan (mem_spanIn_of_le hdom.1 hgT)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorPullbackGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart
universe u

theorem radiusTorsorPullbackIdealDegreeZeroGenerated_of_chartAxioms (k : Type u) [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hgr : GradingProperties k)
    (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hI : IdealSheafProperties k) : RadiusTorsorPullbackIdealDegreeZeroGenerated k := by
  intro K _ _ _ j F W V' N D r hH K' _ _ _ _ T G' hT hTK hG'
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hkey := exists_chart_pullToExtension_eq_spanIn hb hv hm hgr hnf hni hH hTK hG'
  refine ⟨hI.loc ?_, hI.inv_loc ?_, ?_⟩
  · intro R' hR'
    obtain ⟨C, S, hC, -, hR'C, -, ⟨g, hgS, hg0⟩, -, hSC, hgen⟩ := hkey R' hR'
    exact ⟨C, algebraMap K K' '' S, hC, hR'C, ⟨hSC, hgen⟩, ⟨_, ⟨g, hgS, rfl⟩, (map_ne_zero _).2 hg0⟩⟩
  · intro R' hR'
    obtain ⟨C, S, hC, hCinv, hR'C, -, -, hS0, hSC, hgen⟩ := hkey R' hR'
    refine ⟨C, algebraMap K K' '' S, hC, hCinv, hR'C, ⟨hSC, hgen⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨0, algebraMap_mem_extendedGradingPiece_zero hG' (hS0 s hs)⟩
  · intro R' hR'
    obtain ⟨C, S, hC, hCinv, hR'C, hCsub, -, hS0, hSC, hgen⟩ := hkey R' hR'
    refine ⟨C, hC, hCinv, hR'C, hCsub, algebraMap K K' '' S, hSC, ?_, hgen⟩
    rintro _ ⟨s, hs, rfl⟩
    exact algebraMap_mem_extendedGradingPiece_zero hG' (hS0 s hs)

namespace RadiusTorsorChart
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem one_mem_spanIn_of_dominates [FaithfulSMul k K] (hb : ChartAxioms k) {R S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R)
    {T : Set K} (hT : T ⊆ R) (h : (1 : K) ∈ spanIn S T) : (1 : K) ∈ spanIn R T := by
  by_contra hn
  have hsub : T ⊆ nonUnitsIn S := by
    intro t ht
    refine hd.2 ⟨hT ht, fun hU => hn ?_⟩
    have : (1 : K) = t⁻¹ * t := (inv_mul_cancel₀ hU.2.1).symm
    rw [this]
    exact Submodule.smul_mem (Submodule.span R T) (⟨t⁻¹, hU.2.2⟩ : R) (Submodule.subset_span ht)
  have h' := spanIn_mono le_rfl hsub h
  rw [hb.nonU_add hS] at h'
  exact h'.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

end RadiusTorsorChart

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

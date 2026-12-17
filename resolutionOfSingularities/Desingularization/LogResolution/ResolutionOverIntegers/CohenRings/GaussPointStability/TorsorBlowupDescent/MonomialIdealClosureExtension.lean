import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.ExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.MonomialIdealClosureExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isMonomialIdealAt_extendByClosure {mt : ℕ} {t : Fin mt → Λ} (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion Λ t) (hN : NormalizedBlowupProperties Λ) (hI : IdealSheafProperties Λ)
    {X V O : PointSpace Λ K} {π₀ a : IdealSheaf Λ K} (p : ℕ)
    (hp : p.Prime) (hpu : ¬ IsUnit (p : Λ)) (hpπ : ∀ R ∈ X, (p : K) ∈ π₀ R)
    (ht : ∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) (hG : IsGoodOverBase X π₀ V)
    (hP : ∀ R ∈ V, IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R)
    (hOV : O ⊆ V) (ha : ∀ R ∈ O, IsMonomialIdealAt (pullback X π₀) a R) (hc : IsCoherentIdeal V (extendByClosure O a)) :
    ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) (extendByClosure O a) R := by
  intro R hR
  have hX := hG.1
  have hπ := hG.2.1
  have hV := hG.2.2.1
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset hV hR⟩
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨T, -, hTm, hfT, hT⟩ := hMX K X π₀ V unitIdeal p hp hpu hpπ ht hG (ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal V)
      (fun R _ => ToricResolution.SimplicialReduction.isMonomialIdealAt_unitIdeal hX hπ R) R hR (hP R hR) f hf.1
    have hTc : T ⊆ extendByClosure O a R ∩ boundaryMonoid (pullback X π₀) R := by
      intro t ht
      refine ⟨⟨(hTm ht).1, fun R' hR' hle => ?_⟩, hTm ht⟩
      have hmem : R' ∈ normalizedBlowup V unitIdeal :=
        ToricResolution.SimplicialReduction.mem_normalizedBlowup_of_one_mem hN hV (ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal V) (hOV hR') R'.one_mem
      have hfa : f ∈ spanIn R' (a R' ∩ boundaryMonoid (pullback X π₀) R') := by
        rw [← ha R' hR']; exact hf.2 R' hR' hle
      have := hT R' hmem hle (a R' ∩ boundaryMonoid (pullback X π₀) R') Set.inter_subset_right hfa
      rw [← ha R' hR'] at this
      exact this ht
    exact spanIn_mono hTc hfT
  · have h := (hI.at_pt hVo hc hR).2.1
    exact (spanIn_mono Set.inter_subset_left).trans h.subset

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialExtension

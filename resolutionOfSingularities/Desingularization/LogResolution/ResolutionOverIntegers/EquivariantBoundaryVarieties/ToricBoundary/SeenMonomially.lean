import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IdealNormPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm Set
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSeenMonomiallyAt_iff_idealNorm_le (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ blowupLogRegularLocus F s) (hc : w.IsCentredAt R) {w' : LocalSeminorm k K}
    (hb : ∀ J, F.IsAdmissibleIdeal F.X J →
      (∀ (T : Finset K) (c : ℝ), ↑T ⊆ boundaryMonoid (pullback F.X F.π) R → pullback F.X J R ⊆ spanIn R ↑T →
        (∀ m ∈ T, w.v m ≤ c) → idealNorm F.X J w' ≤ c) ∧
      ∃ T : Finset K, ↑T ⊆ boundaryMonoid (pullback F.X F.π) R ∧ pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w')
    {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    (IsSeenMonomiallyAt F s J w ↔ idealNorm F.X J w' ≤ idealNorm F.X J w) ∧ idealNorm F.X J w ≤ idealNorm F.X J w' := by
  have hRn := hR.1
  obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := hRn
  obtain ⟨T, hT, hp, hv⟩ := (hb J hJ).2
  refine ⟨⟨fun h => ?_, fun h => ⟨R, hR, hc, T, hT, hp, fun m hm => le_trans (hv m hm) h⟩⟩, ?_⟩
  · obtain ⟨R', hR', hc', T', hT', hp', hv'⟩ := h
    obtain rfl := eq_of_isCentredAt_of_mem_blowupLogRegularLocus hP hM F hs hR hR' hc hc'
    exact (hb J hJ).1 T' _ hT' hp' hv'
  · exact idealNorm_le_of_forall_pullback_le hP F J w hc hR1 hd (EmptyNormSphere.idealNorm_nonneg _ _ _)
      (fun f hf => (EmptyNormSphere.toFun_le_and_mem_of_mem_spanIn hc (fun m hm => (hT hm).1) (EmptyNormSphere.idealNorm_nonneg _ _ _)
        (fun m hm => hv m hm) (hp hf)).1)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility

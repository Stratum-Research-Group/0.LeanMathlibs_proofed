import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerSuccessor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_pullback_eq_span_of_isPrincipalAt (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : ∀ R ∈ F.X, IsPrincipalAt J R)
    {s : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) (hc : w.IsCentredAt R) :
    ∃ g, pullback F.X J R = spanIn R {g} := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨g, hg⟩ := hJ R0 hR0
  refine ⟨g, subset_antisymm ?_ ?_⟩
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R1, hR1, hd1, hf⟩
    obtain ⟨O, hO, hOd⟩ := hP.cen_val w
    have h01 : R0 = R1 := F.var.2 R0 hR0 R1 hR1 O hO (hOd R0 (EmptyNormSphere.isCentredAt_of_dominates hc hd))
      (hOd R1 (EmptyNormSphere.isCentredAt_of_dominates hc hd1))
    subst h01
    rw [hg] at hf
    exact spanIn_subset_spanIn_of_le hd.1 (fun x hx => Submodule.subset_span hx) hf
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro x rfl
    exact mem_pullback_of_dominates hR0 hd (by rw [hg]; exact Submodule.subset_span rfl)

theorem isSeenMonomiallyAt_of_pullback_eq_span {j : ℕ} (F : EquivariantBoundaryVariety k K j) {s J : IdealSheaf k K} (hJX : ∀ R0 ∈ F.X, J R0 ⊆ R0)
    {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ blowupLogRegularLocus F s) (hc : w.IsCentredAt R) {g : K}
    (hg : pullback F.X J R = spanIn R {g}) (hg0 : g ≠ 0) (hrad : pullback F.X F.π R ⊆ radicalIn R {g}) : IsSeenMonomiallyAt F s J w := by
  have hgJ : g ∈ pullback F.X J R := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨R, hR, hc, {g}, ?_, ?_, ?_⟩
  · intro m hm
    simp only [Finset.coe_singleton, mem_singleton_iff] at hm
    subst hm
    exact ⟨EmptyNormSphere.pullback_subset hJX R hgJ, hg0, hrad⟩
  · rw [hg]; simp
  · intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    exact EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F hJX hc hgJ

theorem isSeenMonomiallyAt_boundaryIdeal_of_isPrincipalAt (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (h : IsSeenMonomiallyAt F s unitIdeal w) : IsSeenMonomiallyAt F s F.π w := by
  obtain ⟨R, hR, hc⟩ := (isSeenMonomiallyAt_unitIdeal_iff F s hw).1 h
  obtain ⟨g, hg⟩ := exists_pullback_eq_span_of_isPrincipalAt hP F hπ hR.1 hc
  have hmod : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hg0 := ne_zero_of_eq_spanIn_singleton (hM.var hmod).1 (hM.var hmod).2.2.2.1.1 hR.1 hg
  refine isSeenMonomiallyAt_of_pullback_eq_span F (subset_of_isCoherentIdeal F F.idl) hR hc hg hg0 ?_
  intro f hf
  refine ⟨EmptyNormSphere.pullback_subset (subset_of_isCoherentIdeal F F.idl) R hf, 1, ?_⟩
  rw [pow_one, ← hg]
  exact hf
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms

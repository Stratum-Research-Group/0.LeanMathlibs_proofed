import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSeenMonomiallyAt_of_principal_generators (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K}
    (hJ : ∀ R0 ∈ F.X, ∃ γ, γ ≠ 0 ∧ γ ∈ R0 ∧ J R0 = spanIn R0 {γ} ∧ F.π R0 ⊆ radicalIn R0 {γ})
    {s : IdealSheaf k K} {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (h : IsSeenMonomiallyAt F s unitIdeal w) : IsSeenMonomiallyAt F s J w := by
  obtain ⟨R, hR, hc⟩ := (isSeenMonomiallyAt_unitIdeal_iff F s hw).1 h
  obtain ⟨g, hg⟩ := exists_pullback_eq_span_of_isPrincipalAt hP F (fun R0 hR0 => let ⟨γ, _, _, h, _⟩ := hJ R0 hR0; ⟨γ, h⟩) hR.1 hc
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR.1
  obtain ⟨γ, hγ0, hγR, hγ, hπγ⟩ := hJ R0 hR0
  have hγg : γ ∈ spanIn R {g} := by
    rw [← hg]; exact mem_pullback_of_dominates hR0 hd (by rw [hγ]; exact Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    unfold spanIn at hγg
    rw [Submodule.span_zero_singleton] at hγg
    exact hγ0 ((Submodule.mem_bot _).1 hγg)
  have hJX : ∀ R1 ∈ F.X, J R1 ⊆ R1 := fun R1 hR1 => by
    obtain ⟨γ1, -, hγ1, h1, -⟩ := hJ R1 hR1
    rw [h1]; exact fun x hx => EmptyNormSphere.mem_of_mem_spanIn (fun y hy => by rw [mem_singleton_iff.1 hy]; exact hγ1) hx
  refine isSeenMonomiallyAt_of_pullback_eq_span F hJX hR hc hg hg0 ?_
  refine spanIn_subset_radicalIn ?_
  rintro f ⟨R1, hR1, hd1, hf⟩
  obtain ⟨O, hO, hOd⟩ := hP.cen_val w
  have h01 : R0 = R1 := F.var.2 R0 hR0 R1 hR1 O hO (hOd R0 (EmptyNormSphere.isCentredAt_of_dominates hc hd))
    (hOd R1 (EmptyNormSphere.isCentredAt_of_dominates hc hd1))
  subst h01
  obtain ⟨hfR, n, hn⟩ := hπγ hf
  refine ⟨hd.1 hfR, n, ?_⟩
  have h1 : f ^ n ∈ spanIn R {γ} := spanIn_subset_spanIn_of_le hd.1 (fun x hx => Submodule.subset_span hx) hn
  exact spanIn_subset_spanIn_of_le le_rfl (fun x hx => by rw [mem_singleton_iff.1 hx]; exact hγg) h1
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms

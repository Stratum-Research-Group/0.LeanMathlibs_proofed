import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization Set
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isPrincipalAt_pullback_of_subset_spanIn_singleton (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {I : IdealSheaf k K}
    (hI : F.IsAdmissibleIdeal F.X I) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) {R' R1 : Subalgebra k K} (hc' : w.IsCentredAt R') (hR1 : R1 ∈ F.X)
    (hd' : Dominates R' R1) {m : K} (hmR : m ∈ R') (hcov : pullback F.X I R' ⊆ spanIn R' {m})
    (hv : w.v m ≤ idealNorm F.X I w) : IsPrincipalAt (pullback F.X I) R' := by
  have hc1 : w.IsCentredAt R1 := by
    first
    | exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc' hd'
    | exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc' hd'
    | exact?
  first
  | obtain ⟨A, hA, hR1A, hAX⟩ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms.isOpenSubspace_self F.var).2 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var.2 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var.1 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var R1 hR1
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, -⟩, hIS⟩ := hI.1 A hA hAX
  have hSR1 : S ⊆ (R1 : Set K) := by
    obtain ⟨q, -, hRq⟩ := hR1A
    intro x hx
    rw [hRq]
    exact Algebra.subset_adjoin (Or.inl (hSA hx))
  obtain ⟨⟨g, hgS, hgv⟩, -⟩ := hP.norm F.var hR1 hc1 hSf ⟨f0, hf0S⟩ hSR1 (hIS R1 hR1A)
  have hgI : g ∈ I R1 := by rw [hIS R1 hR1A]; exact Submodule.subset_span hgS
  have hgpull : g ∈ pullback F.X I R' := NormSphereGermAxioms.mem_pullback_of_dominates hR1 hd' hgI
  obtain ⟨a, ha⟩ := mem_spanIn_singleton_iff.1 (hcov hgpull)
  have hpos : 0 < idealNorm F.X I w := idealNorm_pos_of_isAdmissibleIdeal hM F hI hw
  have e : w.v g = w.v a * w.v m := by rw [← ha, w.mul _ (hc'.1 a.2) _ (hc'.1 hmR)]
  have h1 := (hc'.2 a a.2).1
  have hva : w.v a = 1 := by
    have : 1 ≤ w.v a := by
      by_contra hlt
      push Not at hlt
      have : w.v a * w.v m < w.v g := by
        calc w.v a * w.v m ≤ w.v a * w.v g := mul_le_mul_of_nonneg_left (hgv ▸ hv) (w.nonneg a)
          _ < 1 * w.v g := mul_lt_mul_of_pos_right hlt (hgv ▸ hpos)
          _ = w.v g := one_mul _
      linarith
    linarith
  have haU : IsUnitIn R' a := (toFun_eq_one_iff_isUnitIn hc' a.2).1 hva
  have hmpull : m ∈ pullback F.X I R' := by
    have h := Submodule.smul_mem (Submodule.span R' {f | ∃ R ∈ F.X, Dominates R' R ∧ f ∈ I R})
      (⟨(a : K)⁻¹, haU.2.2⟩ : R') hgpull
    rw [Subalgebra.smul_def, smul_eq_mul, ← ha, ← mul_assoc, inv_mul_cancel₀ haU.2.1, one_mul] at h
    exact h
  exact ⟨m, subset_antisymm hcov (NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (by rintro x rfl; exact hmpull))⟩

theorem nonempty_of_pullback_subset_spanIn (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {I : IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I)
    {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) {R R1 : Subalgebra k K}
    (hR1 : R1 ∈ F.X) (hd : Dominates R R1) (hc : w.IsCentredAt R) {T : Finset K}
    (hcov : pullback F.X I R ⊆ spanIn R ↑T) : T.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  have hc1 : w.IsCentredAt R1 := by
    first
    | exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc hd
    | exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.isCentredAt_of_dominates hc hd
    | exact?
  first
  | obtain ⟨A, hA, hR1A, hAX⟩ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms.isOpenSubspace_self F.var).2 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var.2 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var.1 R1 hR1
  | obtain ⟨A, hA, hR1A, hAX⟩ := F.var R1 hR1
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, -⟩, hIS⟩ := hI.1 A hA hAX
  have hSR1 : S ⊆ (R1 : Set K) := by
    obtain ⟨q, -, hRq⟩ := hR1A
    intro x hx
    rw [hRq]
    exact Algebra.subset_adjoin (Or.inl (hSA hx))
  obtain ⟨⟨g, hgS, hgv⟩, -⟩ := hP.norm F.var hR1 hc1 hSf ⟨f0, hf0S⟩ hSR1 (hIS R1 hR1A)
  have hgI : g ∈ I R1 := by rw [hIS R1 hR1A]; exact Submodule.subset_span hgS
  have hg0 : g ∈ spanIn R ((↑(∅ : Finset K)) : Set K) := hcov (NormSphereGermAxioms.mem_pullback_of_dominates hR1 hd hgI)
  have hpos : 0 < idealNorm F.X I w := idealNorm_pos_of_isAdmissibleIdeal hM F hI hw
  simp only [Finset.coe_empty, spanIn, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hg0
  rw [hg0, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection.toFun_zero] at hgv
  linarith
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility

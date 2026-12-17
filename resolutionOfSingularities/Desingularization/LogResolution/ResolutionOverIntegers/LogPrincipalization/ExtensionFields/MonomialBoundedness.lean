import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.BoundaryMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem eq_spanIn_singleton_of_isCentredAt {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {I : Set K} (hIs : spanIn R I = I)
    {g f : K} (hgR : g ∈ R) (hIg : I ⊆ spanIn R {g}) (hfI : f ∈ I) (hgf : w.v g ≤ w.v f) (hf0 : 0 < w.v f) :
    I = spanIn R {f} := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {g} from hIg hfI)
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr
  have hvf : w.v f = w.v (r : K) * w.v g := by
    rw [← hr]
    exact w.mul _ (hc.1 r.2) _ (hc.1 hgR)
  have hr1 : w.v (r : K) ≤ 1 := (hc.2 r r.2).1
  have hfg' : w.v f ≤ w.v g := by
    rw [hvf]
    nlinarith [w.nonneg g]
  have hvg : 0 < w.v g := lt_of_lt_of_le hf0 hfg'
  have hre : w.v (r : K) = 1 := by
    by_contra hne
    have hlt : w.v (r : K) < 1 := lt_of_le_of_ne hr1 hne
    have hfg2 : w.v f < w.v g := by
      rw [hvf]
      nlinarith [w.nonneg (r : K)]
    linarith
  have hu : IsUnitIn R (r : K) := by
    by_contra hnu
    have h3 := ((hc.2 r r.2).2).2 hnu
    linarith
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span R {g} from hIg hx)
    simp only [Subalgebra.smul_def, smul_eq_mul] at hc'
    apply Submodule.mem_span_singleton.2
    refine ⟨⟨(c : K) * (r : K)⁻¹, R.mul_mem c.2 hu.2.2⟩, ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul]
    rw [← hc', ← hr]
    field_simp [hu.2.1]
  · rw [← hIs]
    exact spanIn_mono (Set.singleton_subset_iff.2 hfI)
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators

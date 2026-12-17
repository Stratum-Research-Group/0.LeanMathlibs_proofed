import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GoodCube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pullback_eq_spanIn_of_dominates [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K)
    {S R1 : Subalgebra k K} (hR1 : R1 ∈ X) (hd : Dominates S R1) (hl : IsLocalSubalgebra S) : pullback X J S = spanIn S (J R1) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R2, hR2, hd2, hf⟩
    rwa [hv.dom_eq hX hR2 hR1 hl hd2 hd] at hf
  · intro hf
    exact ⟨R1, hR1, hd, hf⟩

theorem exists_mem_boundaryMonoid_pullback_eq_spanIn_singleton [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J π : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) (hcos : IsCosupportedIn X J (pullback X π)) {R₀ RU R1 : Subalgebra k K} (hR1 : R1 ∈ X)
    (hd1 : Dominates RU R1) (hd0 : Dominates R₀ RU) (hl0 : IsLocalSubalgebra R₀) (hlU : IsLocalSubalgebra RU)
    (hP : IsPrincipalAt (pullback X J) RU) : ∃ g ∈ boundaryMonoid (pullback X π) R₀, pullback X J R₀ = spanIn R₀ {g} := by
  obtain ⟨g, hg⟩ := hP
  have hd01 := dominates_trans hd0 hd1
  have e0 := pullback_eq_spanIn_of_dominates hv hX J hR1 hd01 hl0
  have eU := pullback_eq_spanIn_of_dominates hv hX J hR1 hd1 hlU
  have hgen : pullback X J R₀ = spanIn R₀ {g} := by
    rw [e0, ← spanIn_spanIn_of_le hd0.1, ← eU, hg, spanIn_spanIn_of_le hd0.1]
  have hgm : g ∈ pullback X J R₀ := by
    rw [hgen]
    exact Submodule.subset_span rfl
  have hgR : g ∈ R₀ := by
    rw [e0] at hgm
    have hsub : J R1 ⊆ (R₀ : Set K) := fun x hx => hd01.1 (idealSheaf_subset_of_isCoherentIdeal X J hX hJ R1 hR1 hx)
    have key : ∀ x ∈ spanIn R₀ (J R1), x ∈ R₀ := by
      intro x hx
      unfold spanIn at hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hsub hy
      | zero => exact R₀.zero_mem
      | add x y _ _ hx hy => exact R₀.add_mem hx hy
      | smul r x _ hx =>
        rw [Subalgebra.smul_def]
        exact R₀.mul_mem r.2 hx
    exact key g hgm
  refine ⟨g, ⟨hgR, ?_, ?_⟩, hgen⟩
  · rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hv hX hJ hR1
    have hfm : f ∈ pullback X J R₀ := by
      rw [e0]
      exact Submodule.subset_span hf
    rw [hgen, mem_spanIn_singleton_iff] at hfm
    obtain ⟨r, hr⟩ := hfm
    exact hf0 (by rw [← hr, mul_zero])
  · rw [pullback_eq_spanIn_of_dominates hv hX π hR1 hd01 hl0]
    refine spanIn_subset_radicalIn hgR (fun x hx => ?_)
    have hx1 : x ∈ pullback X π R1 := Submodule.subset_span ⟨R1, hR1, dominates_refl R1, hx⟩
    obtain ⟨hxR, n, hn⟩ := hcos R1 hR1 hx1
    refine ⟨hd01.1 hxR, n, ?_⟩
    rw [← hgen, e0]
    exact spanIn_mono_subalgebra hd01.1 hn
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes

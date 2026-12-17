import Desingularization.SemistableReduction.SncBlowups.SpanInRadical
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ξ : Subalgebra k K}
  {ρ : ξ →ₐ[k] K'}

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem mem_imageAlgebra_iff {R : Subalgebra k K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  unfold residueImage
  rw [Subalgebra.mem_map]
  rfl

theorem map_mem_imageAlgebra {R : Subalgebra k K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R :=
  mem_imageAlgebra_iff.2 ⟨f, hf, rfl⟩

theorem imageSet_spanIn_subset {R : Subalgebra k K} (hRξ : R ≤ ξ) {R' : Subalgebra k K'} (hR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ R) : residueImageSet ρ (Desingularization.LogRegularModels.spanIn R S) ⊆ Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ S) := by
  rintro z ⟨f, hf, rfl⟩
  have key : ∀ x, x ∈ Submodule.span R S → ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ Submodule.span R' (residueImageSet ρ S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hRξ (hS hx), Submodule.subset_span ⟨⟨x, hRξ (hS hx)⟩, hx, rfl⟩⟩
    | zero => exact ⟨ξ.zero_mem, by
        have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨ξ.add_mem hx1 hy1, ?_⟩
      have : (⟨x + y, ξ.add_mem hx1 hy1⟩ : ξ) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      rw [this, map_add]; exact add_mem hx2 hy2
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      have ha : (a : K) ∈ ξ := hRξ a.2
      have hm : a • x ∈ ξ := by rw [Subalgebra.smul_def]; exact ξ.mul_mem ha hx1
      refine ⟨hm, ?_⟩
      have : (⟨a • x, hm⟩ : ξ) = ⟨(a : K), ha⟩ * ⟨x, hx1⟩ := Subtype.ext (by simp [Subalgebra.smul_def])
      rw [this, map_mul]
      have h2 := Submodule.smul_mem _ (⟨ρ ⟨(a : K), ha⟩, hR' (map_mem_imageAlgebra _ a.2)⟩ : R') hx2
      convert h2 using 1
  obtain ⟨h, hm⟩ := key f hf
  exact hm

theorem spanIn_imageSet_spanIn {R : Subalgebra k K} (hRξ : R ≤ ξ) {R' : Subalgebra k K'} (hR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (Desingularization.LogRegularModels.spanIn R S)) = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ S) := by
  apply Set.Subset.antisymm
  · exact Submodule.span_le.2 (imageSet_spanIn_subset hRξ hR' hS)
  · refine Submodule.span_mono ?_
    rintro z ⟨f, hf, rfl⟩
    exact ⟨f, Submodule.subset_span hf, rfl⟩

theorem imageSet_singleton {g : K} (hg : g ∈ ξ) : residueImageSet ρ {g} = {ρ ⟨g, hg⟩} := by
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    have : f = ⟨g, hg⟩ := Subtype.ext hf
    rw [this]; rfl
  · rintro rfl
    exact ⟨⟨g, hg⟩, rfl, rfl⟩

theorem exists_lift_of_mem_spanIn_image {R : Subalgebra k K} {T' : Set K'} {L : Set K}
    (hT : ∀ z ∈ T', ∃ m : ξ, (m : K) ∈ L ∧ ρ m = z) :
    ∀ z ∈ Desingularization.LogRegularModels.spanIn (residueImage ρ R) T', ∃ g : ξ, (g : K) ∈ Desingularization.LogRegularModels.spanIn R L ∧ ρ g = z := by
  intro z hz
  change z ∈ Submodule.span (residueImage ρ R) T' at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, hm, rfl⟩ := hT z hz
    exact ⟨m, Submodule.subset_span hm, rfl⟩
  | zero => exact ⟨0, by simp only [ZeroMemClass.coe_zero]; exact zero_mem (Submodule.span R L), map_zero ρ⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, hg1, rfl⟩ := hx
    obtain ⟨g2, hg2, rfl⟩ := hy
    exact ⟨g1 + g2, by simp only [AddMemClass.coe_add]; exact add_mem hg1 hg2, map_add ρ g1 g2⟩
  | smul a x _ hx =>
    obtain ⟨g1, hg1, rfl⟩ := hx
    obtain ⟨t, htR, hta⟩ := mem_imageAlgebra_iff.1 a.2
    refine ⟨t * g1, ?_, ?_⟩
    · have := Submodule.smul_mem (Submodule.span R L) (⟨(t : K), htR⟩ : R) hg1
      simp only [Subalgebra.smul_def] at this
      exact this
    · rw [map_mul, hta, Subalgebra.smul_def, smul_eq_mul]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure

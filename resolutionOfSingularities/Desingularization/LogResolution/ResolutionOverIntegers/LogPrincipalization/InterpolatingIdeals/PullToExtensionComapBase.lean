import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PullbackSpanOfDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase_iff {R : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R ↔ algebraMap K K' x ∈ R := Iff.rfl

theorem isUnitIn_comapBase_iff {R : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) R) x ↔ IsUnitIn R (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_comapBase_iff, mem_comapBase_iff, map_inv₀, map_ne_zero]

theorem isLocalSubalgebra_comapBase {R : Subalgebra k K'} (h : IsLocalSubalgebra R) : IsLocalSubalgebra (comapBase (K := K) R) := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · right
    rw [isUnitIn_comapBase_iff, map_sub, map_one]
    exact h1

theorem dominates_comapBase {R R₀ : Subalgebra k K'} (h : Dominates R R₀) :
    Dominates (comapBase (K := K) R) (comapBase (K := K) R₀) := by
  refine ⟨fun _ hx => h.1 hx, ?_⟩
  rintro f ⟨hf, hnu⟩
  have h0 : algebraMap K K' f ∈ nonUnitsIn R₀ := ⟨hf, fun hu => hnu (isUnitIn_comapBase_iff.2 hu)⟩
  exact ⟨h.1 hf, fun hu => (h.2 h0).2 (isUnitIn_comapBase_iff.1 hu)⟩

theorem algebraMap_mem_spanIn_image_of_le_comapBase {c : Subalgebra k K} {R : Subalgebra k K'} (hle : c ≤ comapBase (K := K) R) {S : Set K} {f : K}
    (hf : f ∈ spanIn c S) : algebraMap K K' f ∈ spanIn R (algebraMap K K' '' S) := by
  change f ∈ Submodule.span c S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ a b =>
    rw [map_add]
    exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have hr : algebraMap K K' (r : K) ∈ R := hle r.2
    have hm : (⟨_, hr⟩ : R) • algebraMap K K' x ∈ Submodule.span R (algebraMap K K' '' S) :=
      Submodule.smul_mem _ _ a
    change algebraMap K K' ((r : K) * x) ∈ Submodule.span R (algebraMap K K' '' S)
    rw [map_mul]
    exact hm

theorem pullToExtension_eq_pullback {X : PointSpace k K} (hX : IsNormalVariety X) {X2 : PointSpace k K'} {R R₂ : Subalgebra k K'}
    {c : Subalgebra k K} (hR : IsLocalSubalgebra R) (hR₂ : R₂ ∈ X2) (d2 : Dominates R R₂) (hc : c ∈ X)
    (dc : Dominates (comapBase (K := K) R₂) c) (J : IdealSheaf k K) : pullToExtension X J R = pullback X2 (pullToExtension X J) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro _ ⟨f, ⟨c', hc', dc', hf⟩, rfl⟩
    obtain rfl : c' = c := eq_of_dominates_of_isLocalSubalgebra hX (isLocalSubalgebra_comapBase hR) hc' hc dc' (dominates_trans (dominates_comapBase d2) dc)
    exact subset_spanIn ⟨R₂, hR₂, d2, subset_spanIn ⟨f, ⟨c', hc', dc, hf⟩, rfl⟩⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro f ⟨R₂', hR₂', d2', hf⟩
    have hsub : (algebraMap K K' '' {f | ∃ c' ∈ X, Dominates (comapBase (K := K) R₂') c' ∧ f ∈ J c'}) ⊆
        algebraMap K K' '' {f | ∃ c' ∈ X, Dominates (comapBase (K := K) R) c' ∧ f ∈ J c'} :=
      Set.image_mono fun g ⟨c', hc', dc', hg⟩ => ⟨c', hc', dominates_trans (dominates_comapBase d2') dc', hg⟩
    exact spanIn_subset_spanIn_of_le d2'.1 (Submodule.span_mono hsub hf)

theorem pullToExtension_pullback (X : PointSpace k K) (R : Subalgebra k K') (J : IdealSheaf k K) :
    pullToExtension X (pullback X J) R = pullToExtension X J R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro _ ⟨f, ⟨c, hc, dc, hf⟩, rfl⟩
    have hsub : {g | ∃ c' ∈ X, Dominates c c' ∧ g ∈ J c'} ⊆
        {f | ∃ c' ∈ X, Dominates (comapBase (K := K) R) c' ∧ f ∈ J c'} :=
      fun g ⟨c', hc', dc', hg⟩ => ⟨c', hc', dominates_trans dc dc', hg⟩
    exact Submodule.span_mono (Set.image_mono hsub) (algebraMap_mem_spanIn_image_of_le_comapBase dc.1 hf)
  · apply spanIn_subset_of_subset_spanIn
    rintro _ ⟨f, ⟨c, hc, dc, hf⟩, rfl⟩
    exact subset_spanIn ⟨f, ⟨c, hc, dc, subset_spanIn ⟨c, hc, dominates_refl c, hf⟩⟩, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase

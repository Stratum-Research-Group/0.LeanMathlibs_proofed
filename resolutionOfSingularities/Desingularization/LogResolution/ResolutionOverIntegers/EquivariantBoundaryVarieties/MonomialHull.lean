import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem subset_of_isCoherentIdeal {V : PointSpace k K} {I : IdealSheaf k K} (hI : IsCoherentIdeal V I) {R : Subalgebra k K}
    (hR : ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) : I R ⊆ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hR
  obtain ⟨S, -, hSA, -, hS⟩ := hI A hA hAV
  rw [hS R hRA]
  exact spanIn_subset_of_subset (hSA.trans (le_of_mem_spec hRA))

theorem exists_isNormalAffineChart_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ X := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hX
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem hA⟩

theorem pullback_subset {X : PointSpace k K} {π : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (R : Subalgebra k K) :
    pullback X π R ⊆ R := by
  refine spanIn_subset_of_subset ?_
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (subset_of_isCoherentIdeal hπ (exists_isNormalAffineChart_of_mem hX hR₀) hf)

variable {j : ℕ} (F : EquivariantBoundaryVariety k K j)

theorem pullback_boundaryIdeal_subset (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := pullback_subset F.var F.idl R

section
variable {W V : PointSpace k K} {I : IdealSheaf k K}

theorem monomialHull_eq_monomialHullInChart (hm1 : MonomialExpansionMinimalExponents k) [FaithfulSMul k K] (hVW : IsOpenSubspace V W) (hI : IsCoherentIdeal V I) {R : Subalgebra k K}
    (hR : R ∈ V) (C : LogCoordinates R (pullback F.X F.π R)) (hs : IsPositiveOrthant C) :
    monomialHull (pullback F.X F.π) I R = monomialHullInChart R C.boundaryEquation (I R) := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have h1 : ∀ C' : LogCoordinates R (pullback F.X F.π R), IsPositiveOrthant C' → MemSpanMinimalExponents R C'.boundaryEquation :=
    fun C' hs' f hf hf0 => (hm1 K (pullback F.X F.π) R C' hpt hs' f hf hf0).2.1
  have hex : ∃ C : LogCoordinates R (pullback F.X F.π R), IsPositiveOrthant C := ⟨C, hs⟩
  unfold monomialHull
  rw [dif_pos hex]
  exact monomialHullInChart_eq_of_isPositiveOrthant hex.choose C hex.choose_spec hs (pullback_boundaryIdeal_subset F R) (h1 _ hex.choose_spec) (h1 C hs)
    (subset_of_isCoherentIdeal hI ⟨A, hA, hRA, hAV⟩)

theorem isMonomialIdealAt_monomialHull (hm1 : MonomialExpansionMinimalExponents k) [FaithfulSMul k K] (hVW : IsOpenSubspace V W) (hsnc : ∀ R ∈ V, IsSncAt (pullback F.X F.π) R)
    (hI : IsCoherentIdeal V I) {R : Subalgebra k K} (hR : R ∈ V) :
    IsMonomialIdealAt (pullback F.X F.π) (monomialHull (pullback F.X F.π) I) R ∧ I R ⊆ monomialHull (pullback F.X F.π) I R ∧
      monomialHull (pullback F.X F.π) I R ⊆ R := by
  obtain ⟨C, hs⟩ := hsnc R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have h1 : MemSpanMinimalExponents R C.boundaryEquation := fun f hf hf0 => (hm1 K (pullback F.X F.π) R C hpt hs f hf hf0).2.1
  unfold IsMonomialIdealAt
  rw [monomialHull_eq_monomialHullInChart F hm1 hVW hI hR C hs]
  exact ⟨monomialHullInChart_eq_spanIn C hs (pullback_boundaryIdeal_subset F R) _, subset_monomialHullInChart C h1 (subset_of_isCoherentIdeal hI ⟨A, hA, hRA, hAV⟩), monomialHullInChart_subset_subalgebra C hs _⟩

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, spanIn_mono h hn⟩

theorem isCosupportedIn_monomialHull (hm1 : MonomialExpansionMinimalExponents k) [FaithfulSMul k K] (hVW : IsOpenSubspace V W) (hsnc : ∀ R ∈ V, IsSncAt (pullback F.X F.π) R)
    (hI : IsCoherentIdeal V I) (hcos : IsCosupportedIn V I (pullback F.X F.π)) : IsCosupportedIn V (monomialHull (pullback F.X F.π) I) (pullback F.X F.π) :=
  fun R hR => (hcos R hR).trans (radicalIn_mono (isMonomialIdealAt_monomialHull F hm1 hVW hsnc hI hR).2.1)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace Domination
section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_trans {R2 R1 R0 : Subalgebra k K} (h1 : Dominates R2 R1) (h0 : Dominates R1 R0) : Dominates R2 R0 :=
  ⟨le_trans h0.1 h1.1, fun _ hf => h1.2 (h0.2 hf)⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem isOpenSubspace_self (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_mem_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R₀, hR₀, hd⟩

theorem eq_of_dominates (hb : ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R R₀ : Subalgebra k K}
    (hR : R ∈ W) (hR₀ : R₀ ∈ W) (hd : Dominates R R₀) : R = R₀ := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact hV.dom_eq hW hR hR₀ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hb hRA) (dominates_refl R) hd

theorem isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf k K} {R : Subalgebra k K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegularPrincipal π R := by
  obtain ⟨⟨C, -⟩, hg⟩ := h
  exact ⟨⟨C⟩, hg⟩

theorem isMonomialIdealAt_self_of_eq_spanIn {P : IdealSheaf k K} {R : Subalgebra k K} (hsub : P R ⊆ (R : Set K)) (hne : ∃ f ∈ P R, f ≠ 0)
    {g : K} (hg : P R = spanIn R {g}) : IsMonomialIdealAt P P R := by
  have hgP : g ∈ P R := hg ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ (Set.mem_singleton g)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hg] at hf
    unfold spanIn at hf
    simp at hf
    exact hf0 hf
  have hgM : g ∈ boundaryMonoid P R := by
    refine ⟨hsub hgP, hg0, fun f hf => ⟨hsub hf, 1, ?_⟩⟩
    rw [pow_one]; rw [hg] at hf; exact hf
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · rw [hg]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono
      (Set.singleton_subset_iff.2 ⟨hg ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ (Set.mem_singleton g), hgM⟩)
  · have h1 : spanIn R (P R ∩ boundaryMonoid P R) ⊆ spanIn R (P R) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono Set.inter_subset_left
    rw [hg, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn le_rfl] at h1
    rw [hg]; exact h1

theorem subset_radicalIn_of_isMonomialIdealAt {π J : IdealSheaf k K} {R : Subalgebra k K} (hm : IsMonomialIdealAt π J R) (hne : ∃ f ∈ J R, f ≠ 0) :
    π R ⊆ radicalIn R (J R) := by
  by_cases h : ∃ g, g ∈ J R ∩ boundaryMonoid π R
  · obtain ⟨g, hgJ, hgM⟩ := h
    intro f hf
    obtain ⟨hfR, n, hn⟩ := hgM.2.2 hf
    exact ⟨hfR, n, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono (Set.singleton_subset_iff.2 hgJ) hn⟩
  · exfalso
    have he : J R ∩ boundaryMonoid π R = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hm, he] at hf
    unfold spanIn at hf
    simp at hf
    exact hf0 hf
end
end Domination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

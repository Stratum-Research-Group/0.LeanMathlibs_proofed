import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FiniteGenerationNormalCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} (G : TorusGrading Λ K j)

theorem isHomogeneous_adjoin_of_mem_iSup_piece (S : Set K)
    (hS : ∀ s ∈ S, s ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin Λ S)) : G.IsHomogeneous (Algebra.adjoin Λ S) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r =>
    exact Submodule.mem_iSup_of_mem 0 ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousAdjoin.algebraMap_mem_piece_zero G r, Subalgebra.algebraMap_mem _ r⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousAdjoin.mul_mem_iSup_piece_inf G ha hb

theorem mem_iSup_piece_inf_of_le {A B : Subalgebra Λ K} (hAB : A ≤ B) {x : K}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B := by
  have hle : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule B := hAB
  exact (iSup_mono (fun l => inf_le_inf_left (G.pc l) hle)) hx

theorem isHomogeneous_adjoinInverse {C : Subalgebra Λ K} (hC : G.IsHomogeneous C) {h : K} {l : Fin j → ℤ} (hh : h ∈ G.pc l) :
    G.IsHomogeneous (adjoinInverse C h) := by
  refine isHomogeneous_adjoin_of_mem_iSup_piece G _ ?_
  rintro s (hs | hs)
  · exact mem_iSup_piece_inf_of_le G (fun y hy => Algebra.subset_adjoin (Or.inl hy)) (hC hs)
  · rw [Set.mem_singleton_iff.1 hs]
    exact Submodule.mem_iSup_of_mem (-l) ⟨G.inv l h hh, Algebra.subset_adjoin (Or.inr rfl)⟩
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {j j' : ℕ} {G : TorusGrading Λ K j} {G' : TorusGrading Λ K' j'}

theorem algebraMap_mem_iSup_piece_inf (θ : (Fin j → ℤ) → (Fin j' → ℤ))
    (hθ : ∀ l x, x ∈ G.pc l → algebraMap K K' x ∈ G'.pc (θ l)) {T : Subalgebra Λ K} {B : Subalgebra Λ K'}
    (hAlgebraMapMem : ∀ x ∈ T, algebraMap K K' x ∈ B) {c : K} (hc : c ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule T) :
    algebraMap K K' c ∈ ⨆ l, G'.pc l ⊓ Subalgebra.toSubmodule B := by
  induction hc using Submodule.iSup_induction' with
  | mem l a ha => exact Submodule.mem_iSup_of_mem (θ l) ⟨hθ l a ha.1, hAlgebraMapMem a ha.2⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb

theorem isHomogeneous_awayMixedLaurentExtension (θ : (Fin j → ℤ) → (Fin j' → ℤ))
    (hθ : ∀ l x, x ∈ G.pc l → algebraMap K K' x ∈ G'.pc (θ l)) {C : Subalgebra Λ K} (hC : G.IsHomogeneous C) {h : K}
    {l : Fin j → ℤ} (hh : h ∈ G.pc l) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (hz : ∀ i, ∃ g, z i ∈ G'.pc g) :
    G'.IsHomogeneous (awayMixedLaurentExtension C h z) := by
  have hCh := isHomogeneous_adjoinInverse G hC hh
  refine isHomogeneous_adjoin_of_mem_iSup_piece G' _ ?_
  rintro s ((hs | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨c, hc, rfl⟩ := Subalgebra.mem_map.1 hs
    exact algebraMap_mem_iSup_piece_inf θ hθ
      (fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))) (hCh hc)
  · obtain ⟨g, hg⟩ := hz i
    exact Submodule.mem_iSup_of_mem g ⟨hg, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  · obtain ⟨g, hg⟩ := hz (Fin.castAdd e₂ i)
    exact Submodule.mem_iSup_of_mem (-g) ⟨G'.inv g _ hg, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces

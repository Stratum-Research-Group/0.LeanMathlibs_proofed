import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageGrading
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] {n : ℕ}

theorem mul_mem_iSup_piece_inf (G : TorusGrading k L n) (C : Subalgebra k L) {x y : L}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C := by
  have inner : ∀ l x, x ∈ G.pc l ⊓ Subalgebra.toSubmodule C → ∀ y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C,
      x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C := by
    intro l x hx y hy
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C) hy ?_ ?_ ?_
    · intro l' y hy
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      exact Submodule.mem_iSup_of_mem (l + l') (Submodule.mem_inf.2 ⟨G.mul _ _ _ _ hx1 hy1,
        (show x * y ∈ C from C.mul_mem hx2 hy2)⟩)
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ h₁ h₂; simp only [mul_add]; exact Submodule.add_mem _ h₁ h₂
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule C) hx ?_ ?_ ?_
  · intro l x hx; exact inner l x hx y hy
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro x₁ x₂ h₁ h₂; simp only [add_mul]; exact Submodule.add_mem _ h₁ h₂

theorem isHomogeneous_away (G : TorusGrading k L n) {B : Subalgebra k L} (hB : G.IsHomogeneous B) {h : L} {l₀ : Fin n → ℤ}
    (hh : h ∈ G.pc l₀) : G.IsHomogeneous (away B h) := by
  intro z hz
  have hBa : B ≤ away B h := fun b hb => Algebra.subset_adjoin (Or.inl hb)
  change z ∈ Algebra.adjoin k ((B : Set L) ∪ {h⁻¹}) at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact iSup_mono (fun l => inf_le_inf_left _ (show Subalgebra.toSubmodule B ≤ Subalgebra.toSubmodule (away B h)
        from hBa)) (hB hx)
    · rw [Set.mem_singleton_iff.1 hx]
      exact Submodule.mem_iSup_of_mem (-l₀) (Submodule.mem_inf.2 ⟨G.inv _ _ hh,
        (show h⁻¹ ∈ away B h from Algebra.subset_adjoin (Or.inr rfl))⟩)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨G.one,
      (show (1 : L) ∈ away B h from (away B h).one_mem)⟩))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_iSup_piece_inf G _ hx hy

theorem mem_spec_away_of_isUnitIn [FaithfulSMul k L] (hb : ChartAxioms k) {B R : Subalgebra k L} {h : L} (hR : R ∈ spec B) (hu : IsUnitIn R h) :
    R ∈ spec (away B h) := by
  have hBR : B ≤ R := ((hb.spec_iff).1 hR).2.1
  refine hb.mid hR (fun b hb' => Algebra.subset_adjoin (Or.inl hb')) ?_
  exact Algebra.adjoin_le (Set.union_subset hBR (Set.singleton_subset_iff.2 hu.2.2))

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition

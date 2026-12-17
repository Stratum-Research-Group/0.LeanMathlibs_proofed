import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_component_iff {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {l : Fin 1 → ℤ} {x : K'} :
    x ∈ G.pc l ↔ HasWeight i μ (l 0) x := by
  have := hG l
  rw [Set.ext_iff] at this
  exact this x

theorem isHomogeneous_of_hasWeight {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasWeight i μ e x) : IsHomogeneous G x :=
  ⟨fun _ => e, (mem_component_iff hG).2 h⟩

theorem exists_hasWeight_of_isHomogeneous {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {x : K'} (h : IsHomogeneous G x) : ∃ e, HasWeight i μ e x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l 0, (mem_component_iff hG).1 hl⟩

theorem isHomogeneousSubalgebra_map {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (D : Subalgebra vk.integer K) : G.IsHomogeneousSubalgebra (D.map (i.restrictScalars vk.integer)) := by
  intro x hx
  have hx0 : x ∈ G.pc 0 := by
    rw [mem_component_iff hG]
    obtain ⟨y, _, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨y, by simp⟩
  exact (le_iSup (fun l => (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (D.map (i.restrictScalars vk.integer))) 0) ⟨hx0, hx⟩

theorem isHomogeneousSubalgebra_of_refines {j : ℕ} {G : TorusGrading vk K' 1} {G' : TorusGrading vk K' j}
    (hconv : ∀ L x, x ∈ G'.pc L → ∃ l, x ∈ G.pc l) {A : Subalgebra vk.integer K'} (h : G'.IsHomogeneousSubalgebra A) : G.IsHomogeneousSubalgebra A := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A) hx'
    (fun L y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  obtain ⟨l, hl⟩ := hconv L y hy.1
  exact (le_iSup (fun l => (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A) l) ⟨hl, hy.2⟩

theorem isWeightInvariant_of_isHomogeneousSubalgebra {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra vk.integer K'} (h : G.IsHomogeneousSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g}) hx'
    (fun l y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  exact Submodule.subset_span ⟨hy.2, l 0, (mem_component_iff hG).1 hy.1⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts

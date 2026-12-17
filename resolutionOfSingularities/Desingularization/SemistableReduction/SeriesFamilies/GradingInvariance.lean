import Desingularization.SemistableReduction.SeriesFamilies.Normalize
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_pc_iff_hasMuWeight {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {l : Fin 1 → ℤ} {x : K'} :
    x ∈ G.pc l ↔ HasMuWeight i μ (l 0) x := by
  have h := hG l
  rw [Set.ext_iff] at h
  exact h x

theorem isHomogeneous_of_hasMuWeight {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {e : ℤ} {x : K'} (h : HasMuWeight i μ e x) : IsHomogeneous G x :=
  ⟨fun _ => e, (mem_pc_iff_hasMuWeight hG).2 h⟩

theorem exists_hasMuWeight_of_isHomogeneous {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {x : K'} (h : IsHomogeneous G x) : ∃ e, HasMuWeight i μ e x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l 0, (mem_pc_iff_hasMuWeight hG).1 hl⟩

theorem gradingInvariant_map {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) (D : Subalgebra k K) : G.IsInvariant (D.map i) := by
  intro x hx
  have hx0 : x ∈ G.pc 0 := by
    rw [mem_pc_iff_hasMuWeight hG]
    obtain ⟨y, _, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨y, by simp⟩
  exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (D.map i)) 0) ⟨hx0, hx⟩

theorem gradingInvariant_of_finer {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K' 1} {G' : Desingularization.LogRegularModels.TorusGrading k K' j}
    (hconv : ∀ L x, x ∈ G'.pc L → ∃ l, x ∈ G.pc l) {A : Subalgebra k K'} (h : G'.IsInvariant A) : G.IsInvariant A := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) hx'
    (fun L y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  obtain ⟨l, hl⟩ := hconv L y hy.1
  exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule A) l) ⟨hl, hy.2⟩

theorem isMuInvariant_of_gradingInvariant {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.LogRegularModels.TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {E : Subalgebra k K'} (h : G.IsInvariant E) :
    IsMuInvariant i μ E := by
  intro x hx
  have hx' := h hx
  refine Submodule.iSup_induction _ (motive := fun y => y ∈ Submodule.span k {g | g ∈ E ∧ IsMuHomogeneous i μ g}) hx'
    (fun l y hy => ?_) (zero_mem _) (fun y z hy hz => add_mem hy hz)
  exact Submodule.subset_span ⟨hy.2, l 0, (mem_pc_iff_hasMuWeight hG).1 hy.1⟩

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts

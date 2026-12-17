import Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators.SpansInSubalgebras
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_homogeneous_generators {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (B : Subalgebra k K) (E0 : Set K) {n : ℕ} (g : Fin n → K)
    (hex : ∃ G' : Set K, G'.Finite ∧ G' ⊆ B ∧ (∀ f ∈ G', Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) ∧ _root_.Desingularization.LogRegularModels.spanIn B G' = _root_.Desingularization.LogRegularModels.spanIn B (E0 ∪ Set.range g)) :
    ∃ (n' : ℕ) (g' : Fin n' → K), (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (g' i)) ∧ (∀ i, g' i ≠ 0) ∧ (∀ i, g' i ∈ B) ∧
      _root_.Desingularization.LogRegularModels.spanIn B (E0 ∪ Set.range g') = _root_.Desingularization.LogRegularModels.spanIn B (E0 ∪ Set.range g) ∧
      ((∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (g i) ∧ g i ≠ 0 ∧ g i ∈ B) → n' = n ∧ Set.range g' = Set.range g) := by
  classical
  by_cases hg : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (g i) ∧ g i ≠ 0 ∧ g i ∈ B
  · exact ⟨n, g, fun i => (hg i).1, fun i => (hg i).2.1, fun i => (hg i).2.2, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨G', hfin, hsub, hhom, hspan⟩ := hex
    have : Fintype ↥(G' \ {0}) := (hfin.subset Set.sdiff_subset).fintype
    let e := Fintype.equivFin ↥(G' \ {0})
    have hrange : Set.range (fun i => ((e.symm i : ↥(G' \ {0})) : K)) = G' \ {0} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm i).2
      · intro hx
        exact ⟨e ⟨x, hx⟩, by simp⟩
    have hE : E0 ⊆ _root_.Desingularization.LogRegularModels.spanIn B (G' \ {0}) := by
      intro x hx
      rw [spanIn_diff_zero, hspan]
      exact mem_spanIn_of_mem (Or.inl hx)
    refine ⟨Fintype.card ↥(G' \ {0}), fun i => ((e.symm i : ↥(G' \ {0})) : K),
      fun i => hhom _ (e.symm i).2.1, fun i => ?_, fun i => hsub (e.symm i).2.1, ?_, fun h => absurd h hg⟩
    · have h0 := (e.symm i).2.2
      simpa using h0
    · rw [hrange, spanIn_union_of_subset hE, spanIn_diff_zero, hspan]

end

end Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators

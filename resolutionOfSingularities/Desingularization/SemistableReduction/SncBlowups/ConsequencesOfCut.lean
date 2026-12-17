import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.UnitQuotientOfMonomials
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
universe u

theorem consequencesOfCut_of_sncLogCoordProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hS : SncLogCoordProperties k) : ConsequencesOfCut k := by
  intro K K' _ _ _ _ π ξ R ρ r c hR hξ hρ hcut
  obtain ⟨C, b, hsnc, hr, hcl⟩ := hcut
  subst hr
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have hcl' : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' ↑(Finset.univ : Finset (Fin C.r)) ∪
      C.y '' ↑(Finset.univ.map b)) := by
    rw [hcl]; congr 2
    · rw [Finset.coe_univ, Set.image_univ]
    · ext w; simp
  have he := (hS.mem C hR hsnc).1
  let u : Fin C.r → ξ := fun i => ⟨C.e i, hRξ (he i).1⟩
  obtain ⟨htr, C', σ, hC', -, -, -⟩ := exists_sncLogCoord_residueImage hS C hR hsnc hξ hρ Finset.univ (Finset.univ.map b) hcl'
    (by simp) {1} u (fun i => rfl) (by simp)
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin] at htr
  have hE := isEssentialPoint_residueImage hR hξ hρ
  refine ⟨htr, hE, hS.normal C' hE hC', ⟨C', hC'⟩, isUnit_div_of_mem_monomials hS C hR hsnc hξ ?_, ?_⟩
  · intro i; rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  · intro x y hgen; exact isMinimalGenerating_append_of_logCoord hS C hR hsnc hξ hρ b hcl x y hgen
end Desingularization.SemistableReduction.SingularLocusIdeals

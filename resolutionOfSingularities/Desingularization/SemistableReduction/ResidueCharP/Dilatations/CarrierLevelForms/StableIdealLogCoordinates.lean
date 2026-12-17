import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_isAffineChart_finite_span_eq {X : ModelSpace vk K} {J : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hJ : IsCoherentIdealSheaf X J) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    ∃ (A₀ : Subalgebra vk.integer K) (S : Set K), IsAffineChart A₀ ∧ spec A₀ ⊆ X ∧ R ∈ spec A₀ ∧ S.Finite ∧ S ⊆ A₀ ∧ J R = span R S := by
  obtain ⟨⟨s, -, -, hch, hcov⟩, -⟩ := hX
  have hR' := hR
  rw [hcov] at hR'
  obtain ⟨A₀, hA₀, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hsub : spec A₀ ⊆ X := by
    rw [hcov]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA₀
  obtain ⟨S, hSf, hSA, -, hS⟩ := hJ A₀ (hch A₀ hA₀) hsub
  exact ⟨A₀, S, hch A₀ hA₀, hsub, hRA, hSf, hSA, hS R hRA⟩

end

end Desingularization.SemistableReduction.LevelIdeals

import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal Pointwise
universe u

namespace TiltPointsOverBase

theorem top_eq_localizationAt_bot {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (A' : Subalgebra kb Kb)
    (hfr : ∀ x : Kb, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b) : (⊤ : Subalgebra kb Kb) = localizationAt A' ⊥ := by
  refine le_antisymm (fun x _ => ?_) le_top
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  have h1 : a ∈ localizationAt A' ⊥ := Algebra.subset_adjoin (Or.inl ha)
  have h2 : b⁻¹ ∈ localizationAt A' ⊥ := Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, fun hm => hb0 (by
    have := (Ideal.mem_bot).1 hm
    exact congrArg Subtype.val this), rfl⟩)
  rw [div_eq_mul_inv]
  exact mul_mem h1 h2

end TiltPointsOverBase

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

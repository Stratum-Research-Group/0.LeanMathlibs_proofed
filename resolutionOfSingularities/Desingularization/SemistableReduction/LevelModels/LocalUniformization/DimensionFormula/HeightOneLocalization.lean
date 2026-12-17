import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isRankOneValuation_localizationAt_of_height_le_one (hO : ChartAlgebraHypotheses vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) (P : Ideal R) [hP : P.IsPrime]
    (hh : P.height ≤ 1) (h0 : P ≠ ⊥) : IsRankOneValuation (localizationAt R P) :=
  hO.kr hR P hh h0

theorem localizationAt_le_of_le {R : Subalgebra vk.integer K} {P Q : Ideal R} (hQ : Q.IsPrime) (h : Q ≤ P) : localizationAt R P ≤ localizationAt R Q := by
  refine Algebra.adjoin_le (Set.union_subset (le_localizationAt R Q) ?_)
  rintro x ⟨b, hb, rfl⟩
  exact (isUnitIn_localizationAt (fun h' => hb (h h'))).2.2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest

import Foliation.AllRanks.Global.FieldCriterion.ValuativeCriterionFromProperAndCentre

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem finiteDimensional_adjoin_of_fg (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (B : Subalgebra k E) (hB : B.FG) :
    FiniteDimensional K (IntermediateField.adjoin K (B : Set E)) := by
  obtain ⟨s, hs⟩ := hB
  have heq : IntermediateField.adjoin K (B : Set E) = IntermediateField.adjoin K (s : Set E) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [← hs] at hx
      have hle : Algebra.adjoin k (s : Set E) ≤
          ((IntermediateField.adjoin K (s : Set E)).toSubalgebra.restrictScalars k) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin K _ hy
      exact hle hx
    · apply IntermediateField.adjoin.mono
      intro x hx
      rw [← hs]
      exact Algebra.subset_adjoin hx
  rw [heq]
  haveI : Finite (s : Set E) := s.finite_toSet
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def FractionFieldOfEtaleChartFinite : Prop :=
  FoliationSetting K F X π → ∀ (CS : Stages.ChartFamily k E) (B : Subalgebra k E), Stages.IsEtaleChart K CS B →
    FiniteDimensional K (IntermediateField.adjoin K (B : Set E))

theorem fractionFieldOfEtaleChartFinite : FractionFieldOfEtaleChartFinite K F X π := by
  intro h0 CS B hB
  haveI : Algebra.IsAlgebraic K E := h0.2.2.2.1
  exact finiteDimensional_adjoin_of_fg K B hB.1.1

end Foliation.AllRanks.Global.FieldCriterion

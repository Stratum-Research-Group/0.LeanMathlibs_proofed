import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

variable (k : Type u) [Field k]

def ForAllAlgClosedValued (X : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), X Ω w

theorem terminalPointsExist_of_hasPolynomialFamilyOfNotAbhyankar (hT : ForAllAlgClosedValued k fun Ω _ _ w => ExistsTerminalOfUnboundedDerivation k Ω w)
    (hS : ForAllAlgClosedValued k fun Ω _ _ w => ExistsTerminalOfBoundedDerivationsOverconvergent k Ω w) (hO : HasOverconvergentFamilyOfHasPolynomialFamily k) (hB : HasPolynomialFamilyOfNotAbhyankar k) (n : ℕ) :
    ForAllAlgClosedValued k fun Ω _ _ w => LocalMonomialization.TerminalPointsExist k Ω w n := by
  intro Ω _ _ _ w K hK _ hc
  by_cases ht : HasBoundedDerivations k (Desingularization.restrict w K)
  · exact hS Ω w K hK ht (hO _ _ hK (hB _ _ hK ht hc))
  · exact hT Ω w K hK ht

end Desingularization.SemistableReduction.AlgClosedValuedFields

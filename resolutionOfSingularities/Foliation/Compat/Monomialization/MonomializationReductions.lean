import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Monomialization.LocalMonomializationProperties
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Foliation.Compat.Monomialization
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
def UniformizationOfNonImmediatePthRoot : Prop :=
  ∀ (K : IntermediateField k Ω) (z : Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → z ^ p ∈ K → z ∉ K →
    ¬ Desingularization.SemistableReduction.LocalMonomialization.IsImmediate w K (K ⊔ k⟮z⟯) → Desingularization.SemistableReduction.LocalMonomialization.HasLocalMonomialization w K → Desingularization.SemistableReduction.LocalMonomialization.HasLocalMonomialization w (K ⊔ k⟮z⟯)
def ExistsTerminalRadicialExtension : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → Desingularization.SemistableReduction.LocalMonomialization.HasPosCorank w K →
    ∃ (K' l : IntermediateField k Ω) (T : Ω) (e : ℕ), K ≤ K' ∧ Algebra.EssFiniteType k K' ∧
      (∀ a ∈ K', a ^ p ^ e ∈ K) ∧ Desingularization.IsTerminalPresentation w K' l T
end Foliation.Compat.Monomialization

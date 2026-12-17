import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PowerMultiplierSet
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isIntegral_of_mem_normalization (hB : SpecLocalizationProperties vk) {A1 : Subalgebra vk.integer K} {z : K} (hz : z ∈ GlobalPrincipalization.normalization A1) :
    IsIntegral A1 z :=
  hB.normal_val.mpr fun O hO hle =>
    (Algebra.adjoin_le (fun _ hx => hB.normal_val.mp hx O hO hle) : GlobalPrincipalization.normalization A1 ≤ O) hz

lemma fg_adjoin_union_of_finite {A : Subalgebra vk.integer K} {X : Set K} (hA : A.FG) (hX : X.Finite) :
    (Algebra.adjoin vk.integer ((A : Set K) ∪ X)).FG := by
  classical
  obtain ⟨t, ht⟩ := hA
  refine ⟨t ∪ hX.toFinset, ?_⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset]
  apply le_antisymm
  · refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
    rw [← ht]; exact Algebra.subset_adjoin
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← ht]
      exact fun x hx => (Algebra.adjoin_mono Set.subset_union_left :
        Algebra.adjoin vk.integer (t : Set K) ≤ Algebra.adjoin vk.integer ((t : Set K) ∪ X)) hx
    · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers

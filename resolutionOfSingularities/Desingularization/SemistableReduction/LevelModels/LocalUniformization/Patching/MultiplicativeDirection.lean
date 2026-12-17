import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.WeightedGaussNormSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialIdealTaylorBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def isMultiplicativeDirection {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem composeExpansions_self_eq_subst_formalGroupLaw (hLogCoordSepTrBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hA : CoeffSpanProperties vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTranslation c 1 τ) :
    ∀ f, composeExpansions τ τ f = subst (formalGroupLaw isMultiplicativeDirection (1 : K)) (τ f) := by
  have hsep := (hLogCoordSepTrBasis K π R hpt c).2
  refine composeExpansions_eq_subst_formalGroupLaw hA τ h0 (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) isMultiplicativeDirection 1 (Empty.elim : Empty → K)
    (by rw [map_one, map_one]) ?_ ?_ (fun b => b.elim)
  · intro f
    have e : Set.range (Sum.elim (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) (Empty.elim : Empty → K)) =
        Set.range (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) := by
      ext y; simp
    show IsSeparable (IntermediateField.adjoin k _) f
    rw [e]; exact Algebra.IsSeparable.isSeparable _ f
  · intro i
    rcases i with i | i | i
    · simp only [isMultiplicativeDirection, Sum.elim_inl, if_true]; exact hτ.1 i
    · simp only [isMultiplicativeDirection, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]; exact hτ.2.1 i
    · simp only [isMultiplicativeDirection, Sum.elim_inr, Bool.false_eq_true, if_false]; exact hτ.2.2 i

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm

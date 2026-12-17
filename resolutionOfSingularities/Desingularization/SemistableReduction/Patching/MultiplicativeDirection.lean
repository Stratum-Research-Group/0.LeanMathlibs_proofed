import Desingularization.SemistableReduction.Patching.WeightedGaussNormSpan
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialIdealBoundsTaylor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.WeightedGaussNorm
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def isMultiplicativeDirection {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem compExpand_eq_subst_logGroupLaw_of_isLogTranslation (hLogCoordSepTrBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hA : CoeffSpanProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTranslation c 1 τ) :
    ∀ f, compExpand τ τ f = subst (logGroupLaw isMultiplicativeDirection (1 : K)) (τ f) := by
  have hsep := (hLogCoordSepTrBasis K π R hpt c).2
  refine compExpand_eq_subst_logGroupLaw_of_translatesCoords hA τ h0 (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) isMultiplicativeDirection 1 (Empty.elim : Empty → K)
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

end Desingularization.SemistableReduction.Cubes.WeightedGaussNorm

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.IteratedWeightedGaussNorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialIdealViaTaylorMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def isLogDirection {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem compExpansion_self_eq_subst_mixedFormalGroupLaw (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hA : PowerSeriesMapProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTaylorTranslation c 1 τ) :
    ∀ f, compExpansion τ τ f = subst (mixedFormalGroupLaw isLogDirection (1 : K)) (τ f) := by
  have hsep := (hLogCoordIsPBasis K π R hpt c).2
  refine compExpansion_eq_subst_mixedFormalGroupLaw hA τ h0 (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) isLogDirection 1 (Empty.elim : Empty → K)
    (by rw [map_one, map_one]) ?_ ?_ (fun b => b.elim)
  · have e : Set.range (Sum.elim (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) (Empty.elim : Empty → K)) =
        Set.range (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) := by
      ext y; simp
    show IsPGenerating (⊤ : Subalgebra k K) _
    rw [e]; exact Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ hsep
  · intro i
    rcases i with i | i | i
    · simp only [isLogDirection, Sum.elim_inl, if_true]; exact hτ.1 i
    · simp only [isLogDirection, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]; exact hτ.2.1 i
    · simp only [isLogDirection, Sum.elim_inr, Bool.false_eq_true, if_false]; exact hτ.2.2 i

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm

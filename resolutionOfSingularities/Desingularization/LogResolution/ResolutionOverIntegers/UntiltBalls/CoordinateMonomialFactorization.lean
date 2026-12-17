import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap

theorem prod_map_flatMap_replicate_eq_prod_pow {M : Type*} [CommMonoid M] {n : ℕ} (α : Fin n → ℕ) (f : Fin n → M) :
    (((List.finRange n).flatMap fun l => List.replicate (α l) l).map f).prod = ∏ l, f l ^ α l := by
  have h : ∀ L : List (Fin n), ((L.flatMap fun l => List.replicate (α l) l).map f).prod =
      (L.map fun l => f l ^ α l).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons]
  rw [h, Fin.prod_univ_def]

theorem prod_map_eq_prod_pow_count {M : Type*} [CommMonoid M] {n : ℕ} (L : List (Fin n)) (f : Fin n → M) :
    (L.map f).prod = ∏ l, f l ^ L.count l := by
  classical
  rw [Finset.prod_list_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun l _ hl => ?_
  rw [List.count_eq_zero_of_not_mem (fun h => hl (List.mem_toFinset.2 h)), pow_zero]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap

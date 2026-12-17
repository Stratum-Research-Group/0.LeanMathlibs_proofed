import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.ExponentWeights
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoefficients
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (hasWeight_prod hasWeight_pow)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

def coordinates : Fin H.s ⊕ Fin H.cc → K'' := Sum.elim H.x H.y

def coordinateWeight : Fin H.s ⊕ Fin H.cc → ℤ := Sum.elim H.dx H.freeCoordWeight

noncomputable def coordinateMonomial (α : Fin H.s ⊕ Fin H.cc → ℕ) : K'' := ∏ i, coordinates H i ^ α i

def coordinateMonomialWeight (α : Fin H.s ⊕ Fin H.cc → ℕ) : ℤ := ∑ i, (α i : ℤ) * coordinateWeight H i

def exponentOfMonomial (α : Fin H.s ⊕ Fin H.cc → ℕ) (n : ℤ) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc :=
  (fun i => (α (Sum.inl i) : ℤ), fun j => (α (Sum.inr j) : ℤ), n)

def coordinateIdealSet : Set K'' := spanIn E (Set.range H.x ∪ Set.range H.y)

theorem range_coordinates : Set.range (coordinates H) = Set.range H.x ∪ Set.range H.y := Set.Sum.elim_range _ _

theorem coordinates_mem (i : Fin H.s ⊕ Fin H.cc) : coordinates H i ∈ E := by
  cases i with
  | inl i => exact (H.x_mem i).1
  | inr j => exact (H.y_mem j).1

theorem hasWeight_coordinates (i : Fin H.s ⊕ Fin H.cc) : HasWeight (K' := K') T (coordinateWeight H i) (coordinates H i) := by
  cases i with
  | inl i => exact H.x_wt i
  | inr j => exact H.y_wt j

theorem coordinates_mem_coordinateIdealSet (i : Fin H.s ⊕ Fin H.cc) : coordinates H i ∈ coordinateIdealSet H := by
  unfold coordinateIdealSet spanIn; rw [← range_coordinates]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem character_exponentOfMonomial (α : Fin H.s ⊕ Fin H.cc → ℕ) (n : ℤ) : character H (exponentOfMonomial H α n) = coordinateMonomial H α * H.ν ^ n := by
  simp only [character, exponentOfMonomial, coordinateMonomial, coordinates, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_natCast]

theorem exponentWeight_exponentOfMonomial (α : Fin H.s ⊕ Fin H.cc → ℕ) (n : ℤ) : exponentWeight H (exponentOfMonomial H α n) = coordinateMonomialWeight H α + n * H.w := by
  simp only [exponentWeight_apply, exponentOfMonomial, coordinateMonomialWeight, coordinateWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem exponentOfMonomial_mem_extendedMonoid (α : Fin H.s ⊕ Fin H.cc → ℕ) (n : ℤ) : exponentOfMonomial H α n ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc :=
  ⟨fun i => by simp [exponentOfMonomial], fun j => by simp [exponentOfMonomial]⟩

theorem coordinateMonomial_mem (α : Fin H.s ⊕ Fin H.cc → ℕ) : coordinateMonomial H α ∈ E :=
  E.prod_mem fun i _ => E.pow_mem (coordinates_mem H i) _

theorem hasWeight_coordinateMonomial (hT : T ≠ 0) (α : Fin H.s ⊕ Fin H.cc → ℕ) : HasWeight (K' := K') T (coordinateMonomialWeight H α) (coordinateMonomial H α) :=
  hasWeight_prod hT _ _ _ fun i _ => hasWeight_pow (hasWeight_coordinates H i) _

theorem coordinateMonomial_add_single (α : Fin H.s ⊕ Fin H.cc → ℕ) (i : Fin H.s ⊕ Fin H.cc) :
    coordinateMonomial H (α + Pi.single i 1) = coordinateMonomial H α * coordinates H i := by
  classical
  simp only [coordinateMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem coordinateMonomialWeight_add_single (α : Fin H.s ⊕ Fin H.cc → ℕ) (i : Fin H.s ⊕ Fin H.cc) :
    coordinateMonomialWeight H (α + Pi.single i 1) = coordinateMonomialWeight H α + coordinateWeight H i := by
  classical
  simp only [coordinateMonomialWeight, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem sum_add_single (α : Fin H.s ⊕ Fin H.cc → ℕ) (i : Fin H.s ⊕ Fin H.cc) :
    ∑ j, (α + Pi.single i 1 : Fin H.s ⊕ Fin H.cc → ℕ) j = ∑ j, α j + 1 := by
  classical
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

def monomialGeneratorsOfWeight (l : ℤ) : Set K'' := {h | ∃ a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc, exponentWeight H a = l ∧ h = character H a}

def remainderTerms (D : ℕ) (l : ℤ) : Set K'' :=
  {g | ∃ α : Fin H.s ⊕ Fin H.cc → ℕ, ∑ i, α i = D ∧ ∃ e, e ∈ E ∧ HasWeight (K' := K') T (l - coordinateMonomialWeight H α) e ∧
    g = coordinateMonomial H α * e}

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration

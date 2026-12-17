import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def FiniteZeros : Prop :=
  ∀ (E P : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] [NormedAlgebra E P] (j : ℕ)
    (f : Fin j → MvPowerSeries (Fin j) E) (c : ℝ), 0 < c → (∀ i, IsRestricted (f i)) →
    (∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → c ≤ ‖Matrix.det (Matrix.of fun i m =>
      evalAt a (MvPowerSeries.map (algebraMap E P) (pairing m (f i))))‖) →
    {a : Fin j → P | (∀ m, ‖a m‖ ≤ 1) ∧
      ∀ i, evalAt a (MvPowerSeries.map (algebraMap E P) (f i)) = 0}.Finite ∧
    ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) →
      (∀ i, evalAt a (MvPowerSeries.map (algebraMap E P) (f i)) = 0) → ∀ m, IsSeparable E (a m)

def firstBreak (p : ℕ) : Prop :=
  ∀ (E P : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
    [IsUltrametricDist P] [IsAlgClosed P] [NormedAlgebra E P] [CharP E p] (j N : ℕ) (u : Fin j → E)
    (z : Fin N → P), IsOrthogonalBasis p u → (∀ m, IsSeparable E (z m) ∧ ‖z m‖ ≤ 1) →
    (∀ g : P ≃ₐ[E] P, (∀ m, ‖g (z m) - z m‖ < 1) → ∀ m, g (z m) = z m) →
    IsOrthogonalBasis p fun m => algebraMap E (IntermediateField.adjoin E (Set.range z)) (u m)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

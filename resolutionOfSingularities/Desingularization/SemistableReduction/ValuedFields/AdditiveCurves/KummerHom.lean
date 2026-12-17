import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def nilpotentSlice (p : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] [CharP O p] (σ : Type) [Fintype σ] [DecidableEq σ]
    (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (i : σ),
    (∀ f, (⇑v)^[p] f = 0) → IsUnit (v (X i)) →
    ∃ (h : MvPowerSeries σ O) (w : σ → MvPowerSeries σ O), v h = 1 ∧ constantCoeff h = 0 ∧
      (∀ j, constantCoeff (w j) = 0) ∧ w i = h ^ p ∧
      (∀ f, v f = 0 ↔ ∃ g : MvPowerSeries σ O, f = subst w g) ∧
      (∀ g : MvPowerSeries σ O, subst w g = (0 : MvPowerSeries σ O) → g = 0) ∧
      ∀ f, ∃ c : Fin p → MvPowerSeries σ O, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

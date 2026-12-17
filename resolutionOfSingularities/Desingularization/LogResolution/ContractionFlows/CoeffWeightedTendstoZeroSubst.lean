import Desingularization.LogResolution.ContractionFlows.TaylorShiftSubstitution
import Desingularization.LogResolution.ContractionFlows.SubstCoeffEstimates
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem coeffWeightedTendstoZero_of_coeffNormLeOne {f : PowerSeries P} (hf : CoeffNormLeOne f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    CoeffWeightedTendstoZero f r :=
  Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_of_coeffNormLeOne hf h0 h1

theorem coeffWeightedTendstoZero_map {g : P →+* P} (hg : IsIsometric g) {f : PowerSeries P} {r : ℝ} (h : CoeffWeightedTendstoZero f r) :
    CoeffWeightedTendstoZero (PowerSeries.map g f) r :=
  coeffWeightedTendstoZero_map_of_norm_eq hg h

theorem coeffWeightedTendstoZero_subst_of_constantCoeff_eq_zero {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1) {ζ : Fin j → PowerSeries P}
    (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0) (hζ : ∀ m, CoeffWeightedTendstoZero (ζ m) r)
    (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F)
    (hF0 : constantCoeff F = 0) :
    CoeffWeightedTendstoZero (subst ζ F) r ∧ ∀ n, ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  have key := Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_subst hr hs0 hs hζ0 hζ hG hF
  exact ⟨key.1, fun n => key.2 n (Or.inr hF0)⟩

theorem coeffWeightedTendstoZero_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : CoeffNormLeOne θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : CoeffWeightedTendstoZero ξ r) {s : ℝ} (hs : 0 ≤ s) :
    CoeffWeightedTendstoZero (PowerSeries.subst θ ξ) r ∧ ((∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s) := by
  have key := Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_powerSeries_subst hr hr1 hθ hθ0 hξ
  exact ⟨key.1, key.2 s hs⟩

theorem exists_lt_one_weightedCoeff_le_of_artinSchreier {p : ℕ} [Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) {η h : PowerSeries P} (hη : CoeffWeightedTendstoZero η r) (hh : CoeffNormLeOne h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s :=
  Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.exists_lt_one_weightedCoeff_le_of_artinSchreier hc hr hr1 hη hh hh0 he

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

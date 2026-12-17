import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitRescaleCurve
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.DecreasingSubstitution
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierSolution Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem isDecreasing_of_integralityCondition {f : PowerSeries P} (hf : IntegralityCondition f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    IsDecreasing f r :=
  Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds.isDecreasing_of_integralityCondition hf h0 h1

theorem isDecreasing_map_of_iso {g : P →+* P} (hg : iso g) {f : PowerSeries P} {r : ℝ} (h : IsDecreasing f r) :
    IsDecreasing (PowerSeries.map g f) r :=
  isDecreasing_map_of_norm_eq hg h

theorem isDecreasing_subst_of_constantCoeff_eq_zero {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1) {ζ : Fin j → PowerSeries P}
    (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0) (hζ : ∀ m, IsDecreasing (ζ m) r)
    (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s) {F : series j P} (hF : IntegralityCondition F)
    (hF0 : constantCoeff F = 0) :
    IsDecreasing (subst ζ F) r ∧ ∀ n, ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  obtain ⟨h1, h2⟩ := isDecreasing_subst hr hs0 hs hζ0 hζ hG hF
  exact ⟨h1, fun n => h2 n (Or.inr hF0)⟩

theorem isDecreasing_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : IntegralityCondition θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : IsDecreasing ξ r) {s : ℝ} (hs : 0 ≤ s) :
    IsDecreasing (PowerSeries.subst θ ξ) r ∧ ((∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s) := by
  obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds.isDecreasing_powerSeries_subst hr hr1 hθ hθ0 hξ
  exact ⟨h1, h2 s hs⟩

theorem gaussNorm_artinSchreier {p : ℕ} [Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) {η h : PowerSeries P} (hη : IsDecreasing η r) (hh : IntegralityCondition h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s :=
  Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds.gaussNorm_artinSchreier hc hr hr1 hη hh hh0 he

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection

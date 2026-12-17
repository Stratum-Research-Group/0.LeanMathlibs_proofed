import Desingularization.SemistableReduction.PthRootSeries.TaylorSubValueOfSubst
import Desingularization.SemistableReduction.PthRootSeries.GaussBoundOfSubst
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem coeffTendstoZeroOnClosedDisc_of_coeffsNormLeOne {f : PowerSeries P} (hf : CoeffsNormLeOne f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    CoeffTendstoZeroOnClosedDisc f r :=
  Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound.coeffTendstoZeroOnClosedDisc_of_coeffsNormLeOne hf h0 h1

theorem coeffTendstoZeroOnClosedDisc_map_of_isIsometric {g : P →+* P} (hg : IsIsometric g) {f : PowerSeries P} {r : ℝ} (h : CoeffTendstoZeroOnClosedDisc f r) :
    CoeffTendstoZeroOnClosedDisc (PowerSeries.map g f) r :=
  coeffTendstoZeroOnClosedDisc_map_of_norm_map_eq hg h

theorem coeffTendstoZeroOnClosedDisc_subst_of_constantCoeff_eq_zero {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1) {ζ : Fin j → PowerSeries P}
    (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0) (hζ : ∀ m, CoeffTendstoZeroOnClosedDisc (ζ m) r)
    (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffsNormLeOne F)
    (hF0 : constantCoeff F = 0) :
    CoeffTendstoZeroOnClosedDisc (subst ζ F) r ∧ ∀ n, ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  have key := coeffTendstoZeroOnClosedDisc_subst_and_norm_coeff_le hr hs0 hs hζ0 hζ hG hF
  exact ⟨key.1, fun n => key.2 n (Or.inr hF0)⟩

theorem coeffTendstoZeroOnClosedDisc_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : CoeffsNormLeOne θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : CoeffTendstoZeroOnClosedDisc ξ r) {s : ℝ} (hs : 0 ≤ s) :
    CoeffTendstoZeroOnClosedDisc (PowerSeries.subst θ ξ) r ∧ ((∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s) := by
  have key := Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound.coeffTendstoZeroOnClosedDisc_powerSeries_subst hr hr1 hθ hθ0 hξ
  exact ⟨key.1, key.2 s hs⟩

theorem exists_norm_coeff_mul_pow_le_lt_one_of_artinSchreier {p : ℕ} [Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) {η h : PowerSeries P} (hη : CoeffTendstoZeroOnClosedDisc η r) (hh : CoeffsNormLeOne h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s :=
  Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound.exists_norm_coeff_mul_pow_le_lt_one_of_artinSchreier hc hr hr1 hη hh hh0 he

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower

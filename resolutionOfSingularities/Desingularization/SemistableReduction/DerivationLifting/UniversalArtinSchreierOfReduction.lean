import Desingularization.SemistableReduction.DerivationLifting.ArtinSchreierSolutionSubstitution
import Desingularization.SemistableReduction.PthRootSeries.UniversalArtinSchreierSolution
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem isUniversalArtinSchreierSolution_of_reduction {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hH : CoeffsNormLeOne H) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffsNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) (he : CoeffsNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X)) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsUniversalArtinSchreierSolution p π H e y := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_mul] at hγ; exact hρ0 hγ.symm
  obtain ⟨h1, h2⟩ := exists_norm_coeff_eq_one_and_coeff_one_ne_zero p hq hq0 he he0 hγ0 K2
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hse : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  have hyEq : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
    have hK1 := congrArg (PowerSeries.subst e) K1
    simp only [PowerSeries.subst_add hse, PowerSeries.subst_sub hse, PowerSeries.subst_mul hse,
      PowerSeries.subst_pow hse, subst_C, K2] at hK1
    rw [K3]
    simp only [PowerSeries.C_apply, map_sub, map_pow] at hK1 ⊢
    set Z := PowerSeries.subst e g + MvPowerSeries.C κ + MvPowerSeries.C ρ * PowerSeries.X with hZ
    have hfrob : Z ^ p = PowerSeries.subst e g ^ p + MvPowerSeries.C κ ^ p +
        MvPowerSeries.C ρ ^ p * PowerSeries.X ^ p := by
      rw [hZ, add_pow_char, add_pow_char, mul_pow]
    have f1 : MvPowerSeries.C (σ := Unit) π ^ (p - 1) * MvPowerSeries.C π = MvPowerSeries.C π ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    have f2 : MvPowerSeries.C (σ := Unit) c * MvPowerSeries.C π ^ p = 1 := by
      rw [← map_pow, ← map_mul, hc, map_one]
    have f3 : MvPowerSeries.C (σ := Unit) ρ ^ p = MvPowerSeries.C β := by rw [← map_pow, hρ]
    have f4 : MvPowerSeries.C (σ := Unit) γ * MvPowerSeries.C β = MvPowerSeries.C ρ := by
      rw [← map_mul, hγ]
    rw [mul_pow, hfrob]
    linear_combination (-(MvPowerSeries.C (σ := Unit) π ^ p)) * hK1 -
      Z * f1 + MvPowerSeries.C π ^ p * PowerSeries.X ^ p * f3 + MvPowerSeries.C π ^ p * PowerSeries.X * f4 +
      PowerSeries.subst e H * f2
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := by
    rw [K3]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ⟨B, norm_coeff_subst_le he he0' hB hg⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ())))
  have hyI : CoeffsNormLeOne y := by
    refine coeffsNormLeOne_of_artinSchreier_of_bounded p hyB (c := π ^ (p - 1)) ?_ ?_
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ1 (by have := hp.out.two_le; omega)
    · have : y ^ p - MvPowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := hyEq
      rw [this]; exact norm_coeff_subst_le he he0' zero_le_one ((coeffsNormLeOne_powerSeries_iff H).1 hH)
  exact ⟨he0, he, h1, h2, hyI, hyEq, fun Q _ _ i hi σ _ x f hx hx0 hf hf0 hxeq =>
    exists_subst_eq_of_artinSchreier_solution p hπ hc hρ0 hρ hγ hγ1 hB hg hq hq0 hq1 he0 K1 K2 K3 Q i hi σ x f hx hx0 hf hf0 hxeq⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier

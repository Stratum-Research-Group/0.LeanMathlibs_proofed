import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.ArtinSchreierReductionOfNonsplit
import Desingularization.SemistableReduction.PthRootSeries.DominantTermInterval
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem artinSchreierReductionOfNonsplit_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] :
    ArtinSchreierReductionOfNonsplit k p := by
  intro P _ _ _ hBig π H hπ _ hH hns hfin
  haveI : CompleteSpace P := ArtinSchreierOnDisc.completeSpace_of_sphericallyComplete hBig.sph
  haveI : IsAlgClosed P := hBig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)]
    exact hBig.triv _ (fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h))
  have hH1 := (coeffsNormLeOne_powerSeries_iff H).1 hH
  set F : PowerSeries P := PowerSeries.C (π ^ p)⁻¹ * H with hFdef
  set A : ℝ := max 1 (‖π ^ p‖⁻¹) with hAdef
  have hA : 1 ≤ A := le_max_left _ _
  have hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ A := by
    intro n
    rw [hFdef, PowerSeries.coeff_C_mul, norm_mul, norm_inv]
    exact (mul_le_of_le_one_right (by positivity) (hH1 n)).trans (le_max_right _ _)
  obtain ⟨g, G, hFeq, hgb, hGb, hGp⟩ := ArtinSchreierOnDisc.exists_eq_constantCoeff_add_pow_sub_self_add p hBig.sph hA F hF
  have hpi : π ^ p ≠ 0 := pow_ne_zero _ hπ
  have hH' : H = PowerSeries.C (π ^ p) * (PowerSeries.C (PowerSeries.constantCoeff F) + (g ^ p - g) + G) := by
    rw [← hFeq, hFdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hpi, map_one, one_mul]
  obtain ⟨hG1, hGle⟩ := ArtinSchreierOnDisc.one_lt_norm_coeff_one_and_dominant p hπ hH' ⟨A, hgb⟩ hGb hnat hGp hBig.onto hns hfin
  set g0 := PowerSeries.constantCoeff g with hg0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hGp 0 (dvd_zero p)
  have hgg : g0 ^ p - g0 = 0 := by
    have := congrArg PowerSeries.constantCoeff hFeq
    simp only [map_add, map_sub, map_pow, PowerSeries.constantCoeff_C, hG0, ← hg0] at this
    linear_combination -this
  refine ⟨g - PowerSeries.C g0, G, ⟨A, fun n => ?_⟩, by simp [hg0], ?_, hG1, hGle⟩
  · rw [map_sub, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hg0, sub_self, norm_zero]; linarith
    · rw [sub_zero]; exact hgb n
  · have hcF : PowerSeries.constantCoeff F = (π ^ p)⁻¹ * PowerSeries.constantCoeff H := by
      rw [hFdef, map_mul, PowerSeries.constantCoeff_C]
    rw [← hcF, sub_pow_char, ← map_pow]
    have hC : PowerSeries.C (g0 ^ p) = (PowerSeries.C g0 : PowerSeries P) := by
      rw [← sub_eq_zero, ← map_sub, hgg, map_zero]
    rw [hC]
    conv_lhs => rw [hFeq]
    ring

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier

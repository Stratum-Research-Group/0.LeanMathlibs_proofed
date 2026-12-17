import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.LimitAdjustment
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

def ReductionData (k : Type u) [Field k] (p : ℕ) : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
    ∀ (π : P) (H : PowerSeries P), π ≠ 0 → ‖π‖ < 1 → IntegralityCondition H →
      (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ SplitsOn p π H 0 r) →
      {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧ R = {r | 0 < r ∧ r < 1 ∧ SplitsOn p π H e₀ r}}.Finite →
      ∃ g G : PowerSeries P, (∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) ∧ PowerSeries.constantCoeff g = 0 ∧
        PowerSeries.C (π ^ p)⁻¹ * H = PowerSeries.C ((π ^ p)⁻¹ * PowerSeries.constantCoeff H) + (g ^ p - g) + G ∧
        1 < ‖PowerSeries.coeff 1 G‖ ∧ ∀ n, ‖PowerSeries.coeff n G‖ ≤ ‖PowerSeries.coeff 1 G‖

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ) [hp : Fact p.Prime]
  [CharP P p]

theorem global_of_not_dvd (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {π y₀ : P} {H : PowerSeries P}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hH : IntegralityCondition H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → SplitsOn p π H 0 r) :
    ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
      ∀ S₀ : P, ‖S₀‖ < 1 →
        Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsUniversallySplit p π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)) H)
          (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ y) := by
  obtain ⟨y1, hy1, -⟩ := hA (1 / 2) (by norm_num) (by norm_num)
  rw [recenter_zero] at hy1
  obtain ⟨hyEq, hy0⟩ := exists_adjustment p hy1 hy₀
  set y := y1 + PowerSeries.C (y₀ - PowerSeries.constantCoeff y1) with hydef
  have hc : π ^ (p - 1) ≠ 0 := pow_ne_zero _ hπ
  have hconv : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) atTop (𝓝 0) := by
    intro r hr0 hr1
    obtain ⟨yr, hyr, hlim⟩ := hA r hr0 hr1
    rw [recenter_zero] at hyr
    obtain ⟨hyrEq, hyr0⟩ := exists_adjustment p hyr hy₀
    have heq : yr + PowerSeries.C (y₀ - PowerSeries.constantCoeff yr) = y :=
      eq_of_definingEquation p (σ := Unit) hc (hyrEq.trans hyEq.symm) (hyr0.trans hy0.symm)
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    show _ = ‖PowerSeries.coeff m y‖ * r ^ m
    rw [← heq, map_add, PowerSeries.coeff_C, if_neg (by omega), add_zero]
  have hyI : IntegralityCondition y := isIntegral_of_tendsto p honto hπ1 hH hyEq hconv
  have hyb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded y := hasBoundedCoeffs_of_isIntegral hyI
  refine ⟨PowerSeries.X, y, PowerSeries.constantCoeff_X, hy0, fun S₀ hS => ?_⟩
  have hcX : PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (PowerSeries.X : PowerSeries P)) = S₀ := by
    rw [recenter_X]; simp
  rw [hcX, recenter_X, add_sub_cancel_left]
  refine exists_subst_of_not_dvd p hπ (isIntegral_recenter hS hyI) ?_
  rw [← recenter_C_mul hS _ hyb, ← recenter_pow hS hyb, ← recenter_sub hS (hasBoundedCoeffs_pow hyb p) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_polynomial_C _) hyb), hyEq]

theorem global_of_dvd {π y₀ : P} {H g G : PowerSeries P} (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hH : IntegralityCondition H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H)
    (hroot : ∀ β : P, ∃ ρ : P, ρ ^ p = β)
    (hgB : ∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hg0 : PowerSeries.constantCoeff g = 0)
    (hdec : PowerSeries.C (π ^ p)⁻¹ * H =
      PowerSeries.C ((π ^ p)⁻¹ * PowerSeries.constantCoeff H) + (g ^ p - g) + G)
    (hG1 : 1 < ‖PowerSeries.coeff 1 G‖) (hGn : ∀ n, ‖PowerSeries.coeff n G‖ ≤ ‖PowerSeries.coeff 1 G‖) :
    ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
      ∀ S₀ : P, ‖S₀‖ < 1 →
        Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsUniversallySplit p π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)) H)
          (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ y) := by
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c := (π ^ p)⁻¹ with hcdef
  have hc : c * π ^ p = 1 := inv_mul_cancel₀ (pow_ne_zero _ hπ)
  set β := PowerSeries.coeff 1 G with hβdef
  have hβ0 : β ≠ 0 := by rintro h; rw [h, norm_zero] at hG1; linarith
  obtain ⟨ρ, hρ⟩ := hroot β
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [zero_pow hp.out.ne_zero] at hρ; exact hβ0 hρ.symm
  set γ := ρ / β with hγdef
  have hγ : γ * β = ρ := div_mul_cancel₀ ρ hβ0
  have hρn : ‖ρ‖ ^ p = ‖β‖ := by rw [← norm_pow, hρ]
  have hρ1 : 1 < ‖ρ‖ := by
    by_contra h; push Not at h
    have := pow_le_one₀ (norm_nonneg ρ) h (n := p); linarith
  have hγ1 : ‖γ‖ < 1 := by
    rw [hγdef, norm_div, ← hρn, div_lt_one (by positivity)]
    exact lt_self_pow₀ hρ1 hp.out.one_lt
  set q := PowerSeries.C β⁻¹ * G with hqdef
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    have := congrArg PowerSeries.constantCoeff hdec
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, hg0] at this
    rw [zero_pow hp.out.ne_zero, sub_zero, add_zero] at this
    linear_combination -this
  have hq : IntegralityCondition q := by
    rw [isIntegral_powerSeries_iff]; intro n
    rw [hqdef, PowerSeries.coeff_C_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hGn n
  have hq0 : PowerSeries.constantCoeff q = 0 := by rw [hqdef, map_mul, hG0, mul_zero]
  have hq1c : PowerSeries.coeff 1 q = 1 := by rw [hqdef, PowerSeries.coeff_C_mul, ← hβdef, inv_mul_cancel₀ hβ0]
  have hq1 : ‖PowerSeries.coeff 1 q‖ = 1 := by rw [hq1c, norm_one]
  have hu : IsUnit (PowerSeries.coeff 1 q) := by rw [hq1c]; exact isUnit_one
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLi : IntegralityCondition L := isIntegral_inverseSubst hq hu hq1
  have hL0 : PowerSeries.constantCoeff L = 0 := PowerSeries.constantCoeff_substInvOfIsUnit q hu
  have hqL : PowerSeries.subst L q = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right q hq0 hu
  set u : PowerSeries P := PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X with hudef
  have hX : IntegralityCondition (PowerSeries.X : PowerSeries P) := by
    rw [isIntegral_powerSeries_iff]; intro n; rw [PowerSeries.coeff_X]; split_ifs <;> simp
  have hui : IntegralityCondition u := hasBoundedCoeffs_sub (isIntegral_pow hX p)
    (fun I => (hasBoundedCoeffs_C_mul γ hX I).trans (by rw [mul_one]; exact hγ1.le))
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [hudef, hp.out.ne_zero]
  have hu0' : MvPowerSeries.constantCoeff u = 0 := hu0
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0'
  have hsL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  set e := PowerSeries.subst u L with hedef
  have hei : IntegralityCondition e := hasBoundedCoeffs_subst hui hu0' zero_le_one ((isIntegral_powerSeries_iff L).1 hLi)
  have he0 : PowerSeries.constantCoeff e = 0 := PowerSeries.constantCoeff_subst_eq_zero hu0' L hL0
  have K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [hedef, ← PowerSeries.subst_comp_subst_apply hsL hsu, hqL, PowerSeries.subst_X hsu]
  set κ := y₀ / π with hκ
  have hcκ : c * PowerSeries.constantCoeff H = κ ^ p - κ := by
    have hπp : π ^ (p - 1) * π = π ^ p := pow_sub_one_mul hp.out.ne_zero π
    rw [← hy₀, hcdef, hκ, div_pow, ← hπp]
    field_simp
  have K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q := by
    rw [hdec, hcκ, hqdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_mul]
  set y := PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X) with hydef
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hy0 : PowerSeries.constantCoeff y = y₀ := by
    have h1 : PowerSeries.constantCoeff (PowerSeries.subst e g) = PowerSeries.constantCoeff g := constantCoeff_subst he0' g
    rw [hydef, map_mul, map_add, map_add, map_mul, h1, hg0, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hκ]
    field_simp
    simp
  refine ⟨e, y, he0, hy0, fun S₀ hS => ?_⟩
  exact exists_point_of_dvd p hπ hπ1 hc hρ0 hρ hγ hγ1 hH hB0 hB hq hq0 hq1 hei he0 K1 K2 rfl hS

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction

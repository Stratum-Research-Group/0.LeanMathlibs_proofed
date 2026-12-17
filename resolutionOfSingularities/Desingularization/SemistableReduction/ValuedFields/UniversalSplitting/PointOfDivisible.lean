import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SubstitutionOfNotDivisible
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ) [hp : Fact p.Prime]
  [CharP P p]

theorem hasBoundedCoeffs_polynomial_C (a : P) : IsBounded (PowerSeries.C a : PowerSeries P) := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C a

theorem hasBoundedCoeffs_polynomial_X : IsBounded (PowerSeries.X : PowerSeries P) := hasBoundedCoeffs_X ()

theorem recenter_unit {S₀ : P} (hS : ‖S₀‖ < 1) (γ : P) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) =
      PowerSeries.C (S₀ ^ p - γ * S₀) + (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) := by
  haveI : CharP (PowerSeries P) p := charP_mvPolynomial (σ := Unit) p
  have hbX : IsBounded (PowerSeries.X : PowerSeries P) := hasBoundedCoeffs_polynomial_X
  rw [recenter_sub hS (hasBoundedCoeffs_pow hbX p) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_polynomial_C γ) hbX), recenter_pow hS hbX, recenter_C_mul hS γ hbX, recenter_X,
    add_pow_char, map_sub, map_pow, map_mul]
  ring

theorem exists_point_of_dvd {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hH : IntegralityCondition H) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : IntegralityCondition q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) (he : IntegralityCondition e)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X))
    {S₀ : P} (hS : ‖S₀‖ < 1) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsUniversallySplit p π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)) H)
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ y) := by
  set a := PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e) with ha_def
  have ha1 : ‖a‖ < 1 := (norm_constantCoeff_recenter_le he he0 S₀ hS.le).trans_lt hS
  set e' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_recenter_sub S₀ e
  have he'0' : MvPowerSeries.constantCoeff e' = 0 := he'0
  have hse' : PowerSeries.HasSubst e' := PowerSeries.HasSubst.of_constantCoeff_zero he'0'
  have he'i : IntegralityCondition e' := isIntegral_recenter_sub he hS
  set qa := PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a q) with hqa_def
  set q' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a q - PowerSeries.C qa with hq'_def
  have hq'0 : PowerSeries.constantCoeff q' = 0 := constantCoeff_recenter_sub a q
  have hq'i : IntegralityCondition q' := isIntegral_recenter_sub hq ha1
  have hqsplit : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a q = q' + PowerSeries.C qa := by rw [hq'_def]; ring
  have hgb : IsBounded g := ⟨B, fun I => by rw [single_isUnit I]; exact hg _⟩
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have h2 := recenter_subst he he0 (hasBoundedCoeffs_of_isIntegral hq) hS
  rw [K2, recenter_unit p hS, ← ha_def, ← he'_def, hqsplit, PowerSeries.subst_add hse', subst_C,
    ← PowerSeries.C_apply] at h2
  have hcs : PowerSeries.constantCoeff (PowerSeries.subst e' q') = 0 := by
    have := constantCoeff_subst he'0' q'; rw [hq'0] at this; exact this
  have hqa : qa = S₀ ^ p - γ * S₀ := by
    have := congrArg PowerSeries.constantCoeff h2
    simp only [map_add, map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      hcs, zero_add] at this
    rw [zero_pow hp.out.ne_zero, mul_zero, sub_zero, add_zero] at this
    exact this.symm
  have K2' : PowerSeries.subst e' q' = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [hqa] at h2; linear_combination -h2
  have hqb : IsBounded q := hasBoundedCoeffs_of_isIntegral hq
  have hHb : IsBounded H := hasBoundedCoeffs_of_isIntegral hH
  set κ' := κ + ρ * S₀ with hκ'
  have hsκ : κ' ^ p - κ' = κ ^ p - κ + β * qa := by
    rw [hκ', add_pow_char, mul_pow, hρ, hqa]; linear_combination S₀ * hγ
  have K1' : PowerSeries.C c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a H = PowerSeries.C (κ' ^ p - κ') + (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a g ^ p - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a g) +
      PowerSeries.C β * q' := by
    have h := congrArg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a) K1
    rw [recenter_C_mul ha1 c hHb, recenter_add ha1 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_add (hasBoundedCoeffs_polynomial_C _) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hgb p) hgb))
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_polynomial_C β) hqb), recenter_add ha1 (hasBoundedCoeffs_polynomial_C _) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hgb p) hgb), recenter_C,
      recenter_sub ha1 (hasBoundedCoeffs_pow hgb p) hgb, recenter_pow ha1 hgb, recenter_C_mul ha1 β hqb, hqsplit] at h
    rw [h, hsκ, map_add, map_mul]
    ring
  have hsg : IsBounded (PowerSeries.subst e g) := ⟨B, hasBoundedCoeffs_subst he he0' hB hg⟩
  have K3' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ y = PowerSeries.C π * (PowerSeries.subst e' (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter a g) + PowerSeries.C κ' +
      PowerSeries.C ρ * PowerSeries.X) := by
    rw [K3, recenter_C_mul hS π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_add (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_add hsg (hasBoundedCoeffs_polynomial_C _)) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_polynomial_C ρ) hasBoundedCoeffs_polynomial_X)),
      recenter_add hS (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_add hsg (hasBoundedCoeffs_polynomial_C _)) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_polynomial_C ρ) hasBoundedCoeffs_polynomial_X), recenter_add hS hsg (hasBoundedCoeffs_polynomial_C _),
      recenter_C, recenter_C_mul hS ρ hasBoundedCoeffs_polynomial_X, recenter_X, recenter_subst he he0 hgb hS, ← ha_def, ← he'_def, hκ', map_add,
      map_mul]
    ring
  have hu : IsUnit (PowerSeries.coeff 1 q) := by
    refine Ne.isUnit fun h0 => ?_; rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLi : IntegralityCondition L := isIntegral_inverseSubst hq hu hq1
  have hL0 : PowerSeries.constantCoeff L = 0 := PowerSeries.constantCoeff_substInvOfIsUnit q hu
  have hLq : PowerSeries.subst q L = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left q hq0 hu
  have hqa1 : ‖qa‖ < 1 := (norm_constantCoeff_recenter_le hq hq0 a ha1.le).trans_lt ha1
  set ℓ := PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter qa L) with hℓ
  set L' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter qa L - PowerSeries.C ℓ with hL'
  have hL'0 : PowerSeries.constantCoeff L' = 0 := constantCoeff_recenter_sub qa L
  have hL'i : IntegralityCondition L' := isIntegral_recenter_sub hLi hqa1
  have hq'0' : MvPowerSeries.constantCoeff q' = 0 := hq'0
  have hsq' : PowerSeries.HasSubst q' := PowerSeries.HasSubst.of_constantCoeff_zero hq'0'
  have h3 := recenter_subst hq hq0 (hasBoundedCoeffs_of_isIntegral hLi) ha1
  rw [hLq, recenter_X, ← hqa_def, ← hq'_def] at h3
  have hsplitL : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter qa L = L' + PowerSeries.C ℓ := by rw [hL']; ring
  rw [hsplitL, PowerSeries.subst_add hsq', subst_C, ← PowerSeries.C_apply] at h3
  have hcs3 : PowerSeries.constantCoeff (PowerSeries.subst q' L') = 0 := by
    have := constantCoeff_subst hq'0' L'; rw [hL'0] at this; exact this
  have hCoeff1 := congrArg (PowerSeries.coeff 1) h3
  rw [map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg one_ne_zero, if_neg one_ne_zero,
    zero_add, add_zero, PowerSeries.coeff_X, if_pos rfl, coeff_one_subst hq'0 hL'0] at hCoeff1
  have hq'1 : ‖PowerSeries.coeff 1 q'‖ = 1 := by
    refine le_antisymm ((isIntegral_powerSeries_iff q').1 hq'i 1) ?_
    have h4 := congrArg norm hCoeff1
    rw [norm_one, norm_mul] at h4
    have := (isIntegral_powerSeries_iff L').1 hL'i 1
    nlinarith [norm_nonneg (PowerSeries.coeff 1 q'), norm_nonneg (PowerSeries.coeff 1 L')]
  exact exists_subst_of_dvd p hπ hπ1 hc hρ0 hρ hγ hγ1 (isIntegral_recenter ha1 hH) hB (hasBoundedCoeffs_recenter ha1 hB hg) hq'i hq'0 hq'1 he'i he'0
    K1' K2' K3'

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction

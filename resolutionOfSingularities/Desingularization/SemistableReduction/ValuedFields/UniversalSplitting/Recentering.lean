import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PowerSeriesExpansion
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem constantCoeff_toPowerSeries (f : PowerSeries P) :
    MvPowerSeries.constantCoeff (toInitialData f) = PowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries]; simp

theorem isAdmissible_baseRing {c : P} (hc : ‖c‖ < 1) : IsAdmissible ‖c‖ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ : Fin 1 => c) :=
  isAdmissible_recenter hc.le fun _ => le_rfl

theorem recenter_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : IsBounded f) (hg : IsBounded g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (f + g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f + Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c g := by
  apply toInitialData.injective
  rw [map_add, toPowerSeries_recenter, toPowerSeries_recenter, toPowerSeries_recenter, map_add,
    comp_add (isAdmissible_baseRing hc) (norm_nonneg c) hc ((hasBoundedCoeffs_toPowerSeries_iff f).2 hf) ((hasBoundedCoeffs_toPowerSeries_iff g).2 hg)]

theorem recenter_mul {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : IsBounded f) (hg : IsBounded g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (f * g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c g := by
  apply toInitialData.injective
  rw [map_mul, toPowerSeries_recenter, toPowerSeries_recenter, toPowerSeries_recenter, map_mul,
    comp_mul (isAdmissible_baseRing hc) (norm_nonneg c) hc ((hasBoundedCoeffs_toPowerSeries_iff f).2 hf) ((hasBoundedCoeffs_toPowerSeries_iff g).2 hg)]

theorem recenter_C (c a : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (PowerSeries.C a) = PowerSeries.C a := by
  apply toInitialData.injective
  rw [toPowerSeries_recenter, toPowerSeries_C, comp_C]

theorem recenter_X (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (PowerSeries.X : PowerSeries P) = PowerSeries.C c + PowerSeries.X := by
  apply toInitialData.injective
  rw [toPowerSeries_recenter, toPowerSeries_X, comp_X, map_add, toPowerSeries_C, toPowerSeries_X, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]

theorem recenter_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : IsBounded f) (hg : IsBounded g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (f - g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c g := by
  rw [eq_sub_iff_add_eq, ← recenter_add hc (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem recenter_pow {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : IsBounded f) (n : ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (f ^ n) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact recenter_C c 1
  | succ n ih => rw [pow_succ, recenter_mul hc (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

theorem recenter_C_mul {c : P} (hc : ‖c‖ < 1) (a : P) {f : PowerSeries P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c (PowerSeries.C a * f) = PowerSeries.C a * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f := by
  rw [recenter_mul hc (f := PowerSeries.C a) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C a) hf, recenter_C]

theorem hasBoundedCoeffs_recenter {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f)‖ ≤ B := by
  intro n
  have hF : IsBounded (toInitialData f) := (hasBoundedCoeffs_toPowerSeries_iff f).2 ⟨B, fun I => by rw [single_isUnit I]; exact hf _⟩
  have h1 := norm_coeff_le_supNorm (hasBoundedCoeffs_comp (isAdmissible_baseRing hc) (norm_nonneg c) hc.le hF) (Finsupp.single 0 n)
  have e1 : PowerSeries.coeff n (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f) =
      MvPowerSeries.coeff (Finsupp.single 0 n) (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ => c) (toInitialData f)) := by
    rw [← toPowerSeries_recenter, coeff_toPowerSeries, Finsupp.single_eq_same]
  rw [e1]
  refine h1.trans ((supNorm_comp_le (isAdmissible_baseRing hc) (norm_nonneg c) hc.le hF).trans (supNorm_le hB fun I => ?_))
  rw [coeff_toPowerSeries]; exact hf _

theorem isIntegral_recenter {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : IntegralityCondition f) : IntegralityCondition (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f) :=
  (isIntegral_powerSeries_iff _).2 (hasBoundedCoeffs_recenter hc zero_le_one ((isIntegral_powerSeries_iff f).1 hf))

theorem hasBoundedCoeffs_of_isIntegral {σ : Type} {f : MvPowerSeries σ P} (hf : IntegralityCondition f) : IsBounded f := ⟨1, hf⟩

theorem norm_constantCoeff_recenter_le {e : PowerSeries P} (he : IntegralityCondition e) (he0 : PowerSeries.constantCoeff e = 0)
    (S₀ : P) (hS : ‖S₀‖ ≤ 1) : ‖PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)‖ ≤ ‖S₀‖ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter, PowerSeries.coeff_mk]
  refine norm_tsum_le_of_le (norm_nonneg _) fun l => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, he0]
  · rw [norm_mul, norm_mul, norm_pow, add_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, one_mul]
    calc ‖PowerSeries.coeff l e‖ * ‖S₀‖ ^ l ≤ 1 * ‖S₀‖ ^ 1 :=
          mul_le_mul ((isIntegral_powerSeries_iff e).1 he l) (pow_le_pow_of_le_one (norm_nonneg _) hS hl)
            (by positivity) zero_le_one
      _ = ‖S₀‖ := by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem isIntegral_recenter_sub {e : PowerSeries P} (he : IntegralityCondition e) {S₀ : P} (hS : ‖S₀‖ < 1) :
    IntegralityCondition (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) := by
  have h1 := isIntegral_recenter hS he
  refine hasBoundedCoeffs_sub h1 (hasBoundedCoeffs_C _ ?_ zero_le_one)
  have := h1 0
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this

theorem constantCoeff_recenter_sub (S₀ : P) (e : PowerSeries P) :
    PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) = 0 := by
  simp

theorem recenter_subst {e f : PowerSeries P} (he : IntegralityCondition e) (he0 : PowerSeries.constantCoeff e = 0)
    (hf : IsBounded f) {S₀ : P} (hS : ‖S₀‖ < 1) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (PowerSeries.subst e f) =
      PowerSeries.subst (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)))
        (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)) f) := by
  set a := PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e) with ha_def
  have ha : ‖a‖ ≤ ‖S₀‖ := norm_constantCoeff_recenter_le he he0 S₀ hS.le
  set e' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_recenter_sub S₀ e
  have he'i : IntegralityCondition e' := isIntegral_recenter_sub he hS
  have hF : IsBounded (toInitialData f) := (hasBoundedCoeffs_toPowerSeries_iff f).2 hf
  set ρ := ‖S₀‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hAdmissible : IsAdmissible ρ (fun _ : Fin 1 => toInitialData e) := fun _ =>
    ⟨(isIntegral_toPowerSeries_iff e).2 he, by rw [constantCoeff_toPowerSeries, he0, norm_zero]; exact hρ0⟩
  have hAE' : IsAdmissible ρ (fun _ : Fin 1 => toInitialData e') := fun _ =>
    ⟨(isIntegral_toPowerSeries_iff e').2 he'i, by rw [constantCoeff_toPowerSeries, he'0, norm_zero]; exact hρ0⟩
  have hAR : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ : Fin 1 => S₀) := isAdmissible_recenter hS.le fun _ => le_rfl
  have hAa : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ : Fin 1 => a) := isAdmissible_recenter hS.le fun _ => ha
  apply toInitialData.injective
  rw [toPowerSeries_recenter, toPowerSeries_subst he0, toPowerSeries_subst he'0, toPowerSeries_recenter,
    ← comp_eq_subst (fun _ => by rw [constantCoeff_toPowerSeries, he0]), ← comp_eq_subst (fun _ => by rw [constantCoeff_toPowerSeries, he'0]),
    comp_comp hAR hAdmissible hρ0 hS hF, comp_comp hAE' hAa hρ0 hS hF]
  congr 1; funext m
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, comp_add hAE' hρ0 hS (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C, comp_X, ← toPowerSeries_recenter, he'_def,
    map_sub, toPowerSeries_C]
  ring

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction

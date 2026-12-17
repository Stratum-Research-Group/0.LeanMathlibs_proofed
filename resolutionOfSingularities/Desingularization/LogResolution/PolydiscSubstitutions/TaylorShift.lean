import Desingularization.LogResolution.PolydiscSubstitutions.PowerSeriesMvFinOneEquiv
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem constantCoeff_powerSeriesAlgEquivMvFinOne (f : PowerSeries P) :
    MvPowerSeries.constantCoeff (powerSeriesAlgEquivMvFinOne f) = PowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesAlgEquivMvFinOne]; simp

theorem isAdmissibleSubst_translateSubst {c : P} (hc : ‖c‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖c‖ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => c) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hc.le fun _ => le_rfl

theorem taylorShift_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f + g) = taylorShift c f + taylorShift c g := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [map_add, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, map_add,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf) ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff g).2 hg)]

theorem taylorShift_mul {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f * g) = taylorShift c f * taylorShift c g := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [map_mul, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, map_mul,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf) ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff g).2 hg)]

theorem taylorShift_C (c a : P) : taylorShift c (PowerSeries.C a) = PowerSeries.C a := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

theorem taylorShift_X (c : P) : taylorShift c (PowerSeries.X : PowerSeries P) = PowerSeries.C c + PowerSeries.X := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, map_add, powerSeriesAlgEquivMvFinOne_C, powerSeriesAlgEquivMvFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

theorem taylorShift_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f - g) = taylorShift c f - taylorShift c g := by
  rw [eq_sub_iff_add_eq, ← taylorShift_add hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem taylorShift_pow {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    taylorShift c (f ^ n) = taylorShift c f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact taylorShift_C c 1
  | succ n ih => rw [pow_succ, taylorShift_mul hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

theorem taylorShift_C_mul {c : P} (hc : ‖c‖ < 1) (a : P) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    taylorShift c (PowerSeries.C a * f) = PowerSeries.C a * taylorShift c f := by
  rw [taylorShift_mul hc (f := PowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) hf, taylorShift_C]

theorem norm_coeff_taylorShift_le {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (taylorShift c f)‖ ≤ B := by
  intro n
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) := (hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 ⟨B, fun I => by rw [finsupp_unit_eq_single I]; exact hf _⟩
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc.le hF) (Finsupp.single 0 n)
  have e1 : PowerSeries.coeff n (taylorShift c f) =
      MvPowerSeries.coeff (Finsupp.single 0 n) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (powerSeriesAlgEquivMvFinOne f)) := by
    rw [← powerSeriesAlgEquivMvFinOne_taylorShift, coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same]
  rw [e1]
  refine h1.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc.le hF).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB fun I => ?_))
  rw [coeff_powerSeriesAlgEquivMvFinOne]; exact hf _

theorem coeffNormLeOne_taylorShift {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (taylorShift c f) :=
  (coeffNormLeOne_powerSeries_iff _).2 (norm_coeff_taylorShift_le hc zero_le_one ((coeffNormLeOne_powerSeries_iff f).1 hf))

theorem hasBoundedCoeffs_of_coeffNormLeOne {σ : Type} {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

theorem norm_constantCoeff_taylorShift_le {e : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (S₀ : P) (hS : ‖S₀‖ ≤ 1) : ‖PowerSeries.constantCoeff (taylorShift S₀ e)‖ ≤ ‖S₀‖ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorShift, PowerSeries.coeff_mk]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun l => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, he0]
  · rw [norm_mul, norm_mul, norm_pow, add_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, one_mul]
    calc ‖PowerSeries.coeff l e‖ * ‖S₀‖ ^ l ≤ 1 * ‖S₀‖ ^ 1 :=
          mul_le_mul ((coeffNormLeOne_powerSeries_iff e).1 he l) (pow_le_pow_of_le_one (norm_nonneg _) hS hl)
            (by positivity) zero_le_one
      _ = ‖S₀‖ := by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem coeffNormLeOne_taylorShift_sub_constantCoeff {e : PowerSeries P} (he : CoeffNormLeOne e) {S₀ : P} (hS : ‖S₀‖ < 1) :
    CoeffNormLeOne (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) := by
  have h1 := coeffNormLeOne_taylorShift hS he
  refine norm_coeff_sub_le h1 (norm_coeff_C_le _ ?_ zero_le_one)
  have := h1 0
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this

theorem constantCoeff_taylorShift_sub_C_constantCoeff (S₀ : P) (e : PowerSeries P) :
    PowerSeries.constantCoeff (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) = 0 := by
  simp

theorem taylorShift_subst {e f : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {S₀ : P} (hS : ‖S₀‖ < 1) :
    taylorShift S₀ (PowerSeries.subst e f) =
      PowerSeries.subst (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e)))
        (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) f) := by
  set a := PowerSeries.constantCoeff (taylorShift S₀ e) with ha_def
  have ha : ‖a‖ ≤ ‖S₀‖ := norm_constantCoeff_taylorShift_le he he0 S₀ hS.le
  have ha1 : ‖a‖ < 1 := ha.trans_lt hS
  set e' := taylorShift S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_taylorShift_sub_C_constantCoeff S₀ e
  have he'i : CoeffNormLeOne e' := coeffNormLeOne_taylorShift_sub_constantCoeff he hS
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) := (hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf
  set ρ := ‖S₀‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hAdmissibleSubst : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne e) := fun _ => ⟨(hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff e).2 he, by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he0, norm_zero]; exact hρ0⟩
  have hAE' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne e') := fun _ => ⟨(hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff e').2 he'i, by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he'0, norm_zero]; exact hρ0⟩
  have hAR : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => le_rfl
  have hAa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => ha
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_subst he0, powerSeriesAlgEquivMvFinOne_subst he'0, powerSeriesAlgEquivMvFinOne_taylorShift,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he0]), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he'0]),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAR hAdmissibleSubst hρ0 hS hF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAE' hAa hρ0 hS hF]
  congr 1; funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hAE' hρ0 hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, ← powerSeriesAlgEquivMvFinOne_taylorShift, he'_def, map_sub,
    powerSeriesAlgEquivMvFinOne_C]
  ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

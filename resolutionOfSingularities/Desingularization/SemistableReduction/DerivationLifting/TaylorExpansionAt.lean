import Desingularization.SemistableReduction.DerivationLifting.PowerSeriesEquivMvPowerSeriesFinOne
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem constantCoeff_powerSeriesEquivMvPowerSeriesFinOne (f : PowerSeries P) :
    MvPowerSeries.constantCoeff (powerSeriesEquivMvPowerSeriesFinOne f) = PowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesEquivMvPowerSeriesFinOne]; simp

theorem admissible_translate_of_norm_lt_one {c : P} (hc : ‖c‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖c‖ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => c) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hc.le fun _ => le_rfl

theorem taylorExpansionAt_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorExpansionAt c (f + g) = taylorExpansionAt c f + taylorExpansionAt c g := by
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [map_add, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, map_add,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (admissible_translate_of_norm_lt_one hc) (norm_nonneg c) hc ((isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff f).2 hf) ((isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff g).2 hg)]

theorem taylorExpansionAt_mul {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorExpansionAt c (f * g) = taylorExpansionAt c f * taylorExpansionAt c g := by
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [map_mul, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, map_mul,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (admissible_translate_of_norm_lt_one hc) (norm_nonneg c) hc ((isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff f).2 hf) ((isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff g).2 hg)]

theorem taylorExpansionAt_C (c a : P) : taylorExpansionAt c (PowerSeries.C a) = PowerSeries.C a := by
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

theorem taylorExpansionAt_X (c : P) : taylorExpansionAt c (PowerSeries.X : PowerSeries P) = PowerSeries.C c + PowerSeries.X := by
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, map_add, powerSeriesEquivMvPowerSeriesFinOne_C, powerSeriesEquivMvPowerSeriesFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

theorem taylorExpansionAt_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorExpansionAt c (f - g) = taylorExpansionAt c f - taylorExpansionAt c g := by
  rw [eq_sub_iff_add_eq, ← taylorExpansionAt_add hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem taylorExpansionAt_pow {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    taylorExpansionAt c (f ^ n) = taylorExpansionAt c f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact taylorExpansionAt_C c 1
  | succ n ih => rw [pow_succ, taylorExpansionAt_mul hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

theorem taylorExpansionAt_C_mul {c : P} (hc : ‖c‖ < 1) (a : P) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    taylorExpansionAt c (PowerSeries.C a * f) = PowerSeries.C a * taylorExpansionAt c f := by
  rw [taylorExpansionAt_mul hc (f := PowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) hf, taylorExpansionAt_C]

theorem norm_coeff_taylorExpansionAt_le {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (taylorExpansionAt c f)‖ ≤ B := by
  intro n
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesEquivMvPowerSeriesFinOne f) := (isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff f).2 ⟨B, fun I => by rw [finsupp_unit_eq_single I]; exact hf _⟩
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (admissible_translate_of_norm_lt_one hc) (norm_nonneg c) hc.le hF) (Finsupp.single 0 n)
  have e1 : PowerSeries.coeff n (taylorExpansionAt c f) =
      MvPowerSeries.coeff (Finsupp.single 0 n) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (powerSeriesEquivMvPowerSeriesFinOne f)) := by
    rw [← powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, coeff_powerSeriesEquivMvPowerSeriesFinOne, Finsupp.single_eq_same]
  rw [e1]
  refine h1.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (admissible_translate_of_norm_lt_one hc) (norm_nonneg c) hc.le hF).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB fun I => ?_))
  rw [coeff_powerSeriesEquivMvPowerSeriesFinOne]; exact hf _

theorem coeffsNormLeOne_taylorExpansionAt {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (taylorExpansionAt c f) :=
  (coeffsNormLeOne_powerSeries_iff _).2 (norm_coeff_taylorExpansionAt_le hc zero_le_one ((coeffsNormLeOne_powerSeries_iff f).1 hf))

theorem isBounded_of_coeffsNormLeOne {σ : Type} {f : MvPowerSeries σ P} (hf : CoeffsNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

theorem norm_constantCoeff_taylorExpansionAt_le {e : PowerSeries P} (he : CoeffsNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (S₀ : P) (hS : ‖S₀‖ ≤ 1) : ‖PowerSeries.constantCoeff (taylorExpansionAt S₀ e)‖ ≤ ‖S₀‖ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorExpansionAt, PowerSeries.coeff_mk]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun l => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, he0]
  · rw [norm_mul, norm_mul, norm_pow, add_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, one_mul]
    calc ‖PowerSeries.coeff l e‖ * ‖S₀‖ ^ l ≤ 1 * ‖S₀‖ ^ 1 :=
          mul_le_mul ((coeffsNormLeOne_powerSeries_iff e).1 he l) (pow_le_pow_of_le_one (norm_nonneg _) hS hl)
            (by positivity) zero_le_one
      _ = ‖S₀‖ := by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem coeffsNormLeOne_taylorExpansionAt_sub_constantCoeff {e : PowerSeries P} (he : CoeffsNormLeOne e) {S₀ : P} (hS : ‖S₀‖ < 1) :
    CoeffsNormLeOne (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e))) := by
  have h1 := coeffsNormLeOne_taylorExpansionAt hS he
  refine norm_coeff_sub_le h1 (norm_coeff_C_le _ ?_ zero_le_one)
  have := h1 0
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this

theorem constantCoeff_taylorExpansionAt_sub_constantCoeff (S₀ : P) (e : PowerSeries P) :
    PowerSeries.constantCoeff (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e))) = 0 := by
  simp

theorem taylorExpansionAt_subst {e f : PowerSeries P} (he : CoeffsNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {S₀ : P} (hS : ‖S₀‖ < 1) :
    taylorExpansionAt S₀ (PowerSeries.subst e f) =
      PowerSeries.subst (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e)))
        (taylorExpansionAt (PowerSeries.constantCoeff (taylorExpansionAt S₀ e)) f) := by
  set a := PowerSeries.constantCoeff (taylorExpansionAt S₀ e) with ha_def
  have ha : ‖a‖ ≤ ‖S₀‖ := norm_constantCoeff_taylorExpansionAt_le he he0 S₀ hS.le
  have ha1 : ‖a‖ < 1 := ha.trans_lt hS
  set e' := taylorExpansionAt S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_taylorExpansionAt_sub_constantCoeff S₀ e
  have he'i : CoeffsNormLeOne e' := coeffsNormLeOne_taylorExpansionAt_sub_constantCoeff he hS
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesEquivMvPowerSeriesFinOne f) := (isBounded_powerSeriesEquivMvPowerSeriesFinOne_iff f).2 hf
  set ρ := ‖S₀‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hAdmissibleSubst : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesEquivMvPowerSeriesFinOne e) := fun _ => ⟨(isIntegral_powerSeriesEquivMvPowerSeriesFinOne_iff e).2 he, by rw [constantCoeff_powerSeriesEquivMvPowerSeriesFinOne, he0, norm_zero]; exact hρ0⟩
  have hAE' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesEquivMvPowerSeriesFinOne e') := fun _ => ⟨(isIntegral_powerSeriesEquivMvPowerSeriesFinOne_iff e').2 he'i, by rw [constantCoeff_powerSeriesEquivMvPowerSeriesFinOne, he'0, norm_zero]; exact hρ0⟩
  have hAR : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => le_rfl
  have hAa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => ha
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, powerSeriesEquivMvPowerSeriesFinOne_subst he0, powerSeriesEquivMvPowerSeriesFinOne_subst he'0, powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesEquivMvPowerSeriesFinOne, he0]), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesEquivMvPowerSeriesFinOne, he'0]),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAR hAdmissibleSubst hρ0 hS hF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAE' hAa hρ0 hS hF]
  congr 1; funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hAE' hρ0 hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, ← powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt, he'_def, map_sub,
    powerSeriesEquivMvPowerSeriesFinOne_C]
  ring

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier

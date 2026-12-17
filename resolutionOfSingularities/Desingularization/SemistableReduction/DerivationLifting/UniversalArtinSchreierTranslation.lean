import Desingularization.SemistableReduction.DerivationLifting.UniversalArtinSchreierIdentity
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ) [hp : Fact p.Prime]
  [CharP P p]

theorem isBounded_C (a : P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C a : PowerSeries P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a

theorem isBounded_X : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()

theorem taylorExpansionAt_X_pow_sub_C_mul_X {S₀ : P} (hS : ‖S₀‖ < 1) (γ : P) :
    taylorExpansionAt S₀ (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) =
      PowerSeries.C (S₀ ^ p - γ * S₀) + (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hbX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries P) := isBounded_X
  rw [taylorExpansionAt_sub hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hbX p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_C γ) hbX), taylorExpansionAt_pow hS hbX, taylorExpansionAt_C_mul hS γ hbX, taylorExpansionAt_X,
    add_pow_char, map_sub, map_pow, map_mul]
  ring

theorem isUniversalArtinSchreierSolution_taylorExpansionAt {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hH : CoeffsNormLeOne H) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffsNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) (he : CoeffsNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X))
    {S₀ : P} (hS : ‖S₀‖ < 1) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsUniversalArtinSchreierSolution p π (taylorExpansionAt (PowerSeries.constantCoeff (taylorExpansionAt S₀ e)) H)
      (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e))) (taylorExpansionAt S₀ y) := by
  set a := PowerSeries.constantCoeff (taylorExpansionAt S₀ e) with ha_def
  have ha1 : ‖a‖ < 1 := (norm_constantCoeff_taylorExpansionAt_le he he0 S₀ hS.le).trans_lt hS
  set e' := taylorExpansionAt S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_taylorExpansionAt_sub_constantCoeff S₀ e
  have he'0' : MvPowerSeries.constantCoeff e' = 0 := he'0
  have hse' : PowerSeries.HasSubst e' := PowerSeries.HasSubst.of_constantCoeff_zero he'0'
  have he'i : CoeffsNormLeOne e' := coeffsNormLeOne_taylorExpansionAt_sub_constantCoeff he hS
  set qa := PowerSeries.constantCoeff (taylorExpansionAt a q) with hqa_def
  set q' := taylorExpansionAt a q - PowerSeries.C qa with hq'_def
  have hq'0 : PowerSeries.constantCoeff q' = 0 := constantCoeff_taylorExpansionAt_sub_constantCoeff a q
  have hq'i : CoeffsNormLeOne q' := coeffsNormLeOne_taylorExpansionAt_sub_constantCoeff hq ha1
  have hqsplit : taylorExpansionAt a q = q' + PowerSeries.C qa := by rw [hq'_def]; ring
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨B, fun I => by rw [finsupp_unit_eq_single I]; exact hg _⟩
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have h2 := taylorExpansionAt_subst he he0 (isBounded_of_coeffsNormLeOne hq) hS
  rw [K2, taylorExpansionAt_X_pow_sub_C_mul_X p hS, ← ha_def, ← he'_def, hqsplit, PowerSeries.subst_add hse', subst_C,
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
  have hqb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q := isBounded_of_coeffsNormLeOne hq
  have hHb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := isBounded_of_coeffsNormLeOne hH
  set κ' := κ + ρ * S₀ with hκ'
  have hsκ : κ' ^ p - κ' = κ ^ p - κ + β * qa := by
    rw [hκ', add_pow_char, mul_pow, hρ, hqa]; linear_combination S₀ * hγ
  have K1' : PowerSeries.C c * taylorExpansionAt a H = PowerSeries.C (κ' ^ p - κ') + (taylorExpansionAt a g ^ p - taylorExpansionAt a g) +
      PowerSeries.C β * q' := by
    have h := congrArg (taylorExpansionAt a) K1
    rw [taylorExpansionAt_C_mul ha1 c hHb, taylorExpansionAt_add ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (isBounded_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_C β) hqb), taylorExpansionAt_add ha1 (isBounded_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb), taylorExpansionAt_C,
      taylorExpansionAt_sub ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb, taylorExpansionAt_pow ha1 hgb, taylorExpansionAt_C_mul ha1 β hqb, hqsplit] at h
    rw [h, hsκ, map_add, map_mul]
    ring
  have hsg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.subst e g) := ⟨B, norm_coeff_subst_le he he0' hB hg⟩
  have K3' : taylorExpansionAt S₀ y = PowerSeries.C π * (PowerSeries.subst e' (taylorExpansionAt a g) + PowerSeries.C κ' +
      PowerSeries.C ρ * PowerSeries.X) := by
    rw [K3, taylorExpansionAt_C_mul hS π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hsg (isBounded_C _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_C ρ) isBounded_X)),
      taylorExpansionAt_add hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hsg (isBounded_C _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_C ρ) isBounded_X), taylorExpansionAt_add hS hsg (isBounded_C _),
      taylorExpansionAt_C, taylorExpansionAt_C_mul hS ρ isBounded_X, taylorExpansionAt_X, taylorExpansionAt_subst he he0 hgb hS, ← ha_def, ← he'_def, hκ', map_add,
      map_mul]
    ring
  have hu : IsUnit (PowerSeries.coeff 1 q) := by
    refine Ne.isUnit fun h0 => ?_; rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLi : CoeffsNormLeOne L := coeffsNormLeOne_substInvOfIsUnit hq hu hq1
  have hL0 : PowerSeries.constantCoeff L = 0 := PowerSeries.constantCoeff_substInvOfIsUnit q hu
  have hLq : PowerSeries.subst q L = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left q hq0 hu
  have hqa1 : ‖qa‖ < 1 := (norm_constantCoeff_taylorExpansionAt_le hq hq0 a ha1.le).trans_lt ha1
  set ℓ := PowerSeries.constantCoeff (taylorExpansionAt qa L) with hℓ
  set L' := taylorExpansionAt qa L - PowerSeries.C ℓ with hL'
  have hL'0 : PowerSeries.constantCoeff L' = 0 := constantCoeff_taylorExpansionAt_sub_constantCoeff qa L
  have hL'i : CoeffsNormLeOne L' := coeffsNormLeOne_taylorExpansionAt_sub_constantCoeff hLi hqa1
  have hq'0' : MvPowerSeries.constantCoeff q' = 0 := hq'0
  have hsq' : PowerSeries.HasSubst q' := PowerSeries.HasSubst.of_constantCoeff_zero hq'0'
  have h3 := taylorExpansionAt_subst hq hq0 (isBounded_of_coeffsNormLeOne hLi) ha1
  rw [hLq, taylorExpansionAt_X, ← hqa_def, ← hq'_def] at h3
  have hsplitL : taylorExpansionAt qa L = L' + PowerSeries.C ℓ := by rw [hL']; ring
  rw [hsplitL, PowerSeries.subst_add hsq', subst_C, ← PowerSeries.C_apply] at h3
  have hcs3 : PowerSeries.constantCoeff (PowerSeries.subst q' L') = 0 := by
    have := constantCoeff_subst hq'0' L'; rw [hL'0] at this; exact this
  have hCoeffOne := congrArg (PowerSeries.coeff 1) h3
  rw [map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg one_ne_zero, if_neg one_ne_zero,
    zero_add, add_zero, PowerSeries.coeff_X, if_pos rfl, coeff_one_subst hq'0 hL'0] at hCoeffOne
  have hq'1 : ‖PowerSeries.coeff 1 q'‖ = 1 := by
    refine le_antisymm ((coeffsNormLeOne_powerSeries_iff q').1 hq'i 1) ?_
    have h4 := congrArg norm hCoeffOne
    rw [norm_one, norm_mul] at h4
    have := (coeffsNormLeOne_powerSeries_iff L').1 hL'i 1
    nlinarith [norm_nonneg (PowerSeries.coeff 1 q'), norm_nonneg (PowerSeries.coeff 1 L')]
  exact isUniversalArtinSchreierSolution_of_reduction p hπ hπ1 hc hρ0 hρ hγ hγ1 (coeffsNormLeOne_taylorExpansionAt ha1 hH) hB (norm_coeff_taylorExpansionAt_le ha1 hB hg) hq'i hq'0 hq'1 he'i he'0
    K1' K2' K3'

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier

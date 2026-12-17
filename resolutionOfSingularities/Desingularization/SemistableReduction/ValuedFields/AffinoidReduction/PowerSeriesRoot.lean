import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FrobeniusPowerField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {n : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {c : Fin n → series n P}

lemma hasSubst_const (hc : UniversalSplitting.ComparisonInjective c) : HasSubst c :=
  hasSubst_of_constantCoeff_zero fun m => (hc.1 m).2

lemma hasBoundedCoeffs_subst (hc : UniversalSplitting.ComparisonInjective c) {g : series n P} (hg : IsBounded g) : IsBounded (subst c g) := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  exact ⟨max C 0, fun I => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le (fun m => (hc.1 m).2)
    (fun m => (hc.1 m).1) hC0 (fun J => (hC J).trans (le_max_left _ _)) I⟩

lemma supNorm_subst (hc : UniversalSplitting.ComparisonInjective c) {g : series n P} (hg : IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst c g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  apply le_antisymm
  · exact supNorm_le (supNorm_nonneg _) fun I => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le
      (fun m => (hc.1 m).2) (fun m => (hc.1 m).1) (supNorm_nonneg _) (fun J => norm_coeff_le_supNorm hg J) I
  · refine supNorm_le (supNorm_nonneg _) fun I => ?_
    obtain ⟨I', hI'⟩ := hc.2 g hg I
    exact hI'.trans (norm_coeff_le_supNorm (hasBoundedCoeffs_subst hc hg) I')

lemma subst_injective (hc : UniversalSplitting.ComparisonInjective c) {g g' : series n P} (hg : IsBounded g) (hg' : IsBounded g')
    (h : subst c g = subst c g') : g = g' := by
  have hs := hasSubst_const hc
  have h0 : subst c (g - g') = 0 := by rw [subst_sub hs, h, sub_self]
  have hb : IsBounded (g - g') := hasBoundedCoeffs_sub hg hg'
  have := supNorm_subst hc hb
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero hb this.symm)

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] {c : Fin n → series n P}

lemma charP_powerSeries : CharP (series n P) p := charP_of_injective_algebraMap (fun a b h => by
    have := congrArg constantCoeff h
    rwa [algebraMap_powerSeries, algebraMap_powerSeries, constantCoeff_C, constantCoeff_C] at this) p

lemma exists_root (hc : UniversalSplitting.IsRadical p c) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ e₀, ∀ e, e₀ ≤ e → ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g := by
  obtain ⟨e₀, he⟩ := hc.2.1
  have hs := hasSubst_const hc.1
  refine ⟨e₀, fun e hee f hf => ?_⟩
  have h0 : ∃ g : series n P, IsBounded g ∧ f ^ p ^ e₀ = subst c g := by
    by_cases hf0 : f = 0
    · exact ⟨0, hasBoundedCoeffs_zero, by rw [hf0, zero_pow (pow_pos hp.out.pos _).ne', ← substAlgHom_apply hs, map_zero]⟩
    obtain ⟨a, ha⟩ := honto (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) (supNorm_nonneg f)
    have ha0 : a ≠ 0 := by
      intro h; rw [h, norm_zero] at ha; exact hf0 (eq_zero_of_supNorm_eq_zero hf ha.symm)
    obtain ⟨g, hg, hfg⟩ := he (a⁻¹ • f) (fun I => by
      rw [coeff_smul, norm_mul, norm_inv, ha]
      have := norm_coeff_le_supNorm hf I
      have hpos : 0 < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := supNorm_pos hf hf0
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact this)
    refine ⟨a ^ p ^ e₀ • g, hasBoundedCoeffs_smul _ hg.isBounded, ?_⟩
    rw [subst_smul hs, ← hfg, smul_pow, ← mul_smul, ← mul_pow, mul_inv_cancel₀ ha0, one_pow,
      one_smul]
  obtain ⟨g, hg, hfg⟩ := h0
  refine ⟨g ^ p ^ (e - e₀), hasBoundedCoeffs_pow hg _, ?_⟩
  rw [subst_pow hs, ← hfg, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hee]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries

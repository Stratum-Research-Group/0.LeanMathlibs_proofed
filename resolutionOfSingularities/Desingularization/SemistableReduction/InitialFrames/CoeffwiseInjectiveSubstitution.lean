import Desingularization.SemistableReduction.InitialFrames.MonomialPrimePowerSums
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {n : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma hasSubst_of_isCoeffwiseInjectiveSubst (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) : HasSubst c :=
  hasSubst_of_constantCoeff_zero fun m => (hc.1 m).2

lemma isBdd_subst (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c g) := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  exact ⟨max C 0, fun I => Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le (fun m => (hc.1 m).2)
    (fun m => (hc.1 m).1) hC0 (fun J => (hC J).trans (le_max_left _ _)) I⟩

lemma supNorm_subst (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le
      (fun m => (hc.1 m).2) (fun m => (hc.1 m).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg J) I
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
    obtain ⟨I', hI'⟩ := hc.2 g hg I
    exact hI'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_subst hc hg) I')

lemma eq_of_subst_eq (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g')
    (h : subst c g = subst c g') : g = g' := by
  have hs := hasSubst_of_isCoeffwiseInjectiveSubst hc
  have h0 : subst c (g - g') = 0 := by rw [subst_sub hs, h, sub_self]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g - g') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hg'
  have := supNorm_subst hc hb
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb this.symm)

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma charP_mvPowerSeries : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) p := charP_of_injective_algebraMap (fun a b h => by
    have := congrArg constantCoeff h
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, constantCoeff_C, constantCoeff_C] at this) p

lemma exists_pow_prime_pow_eq_subst (hc : ArtinSchreierDiscs.IsRadicialFreeSubst p c) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ e₀, ∀ e, e₀ ≤ e → ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g := by
  obtain ⟨e₀, he⟩ := hc.2.1
  have hs := hasSubst_of_isCoeffwiseInjectiveSubst hc.1
  refine ⟨e₀, fun e hee f hf => ?_⟩
  have h0 : ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e₀ = subst c g := by
    by_cases hf0 : f = 0
    · exact ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [hf0, zero_pow (pow_pos hp.out.pos _).ne', ← MvPowerSeries.substAlgHom_apply hs, map_zero]⟩
    obtain ⟨a, ha⟩ := honto (Desingularization.NonarchimedeanAnalysis.supNorm f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
    have ha0 : a ≠ 0 := by
      intro h; rw [h, norm_zero] at ha; exact hf0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hf ha.symm)
    obtain ⟨g, hg, hfg⟩ := he (a⁻¹ • f) (fun I => by
      rw [coeff_smul, norm_mul, norm_inv, ha]
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I
      have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hf hf0
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact this)
    refine ⟨a ^ p ^ e₀ • g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ hg.hasBoundedCoeffs, ?_⟩
    rw [subst_smul hs, ← hfg, smul_pow, ← mul_smul, ← mul_pow, mul_inv_cancel₀ ha0, one_pow,
      one_smul]
  obtain ⟨g, hg, hfg⟩ := h0
  refine ⟨g ^ p ^ (e - e₀), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg _, ?_⟩
  rw [subst_pow hs, ← hfg, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hee]

end

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution

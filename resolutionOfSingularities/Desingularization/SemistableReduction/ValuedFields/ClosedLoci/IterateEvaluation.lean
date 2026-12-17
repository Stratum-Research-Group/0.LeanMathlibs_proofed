import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueFactors
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
  (hd : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

lemma norm_sub_lt_of_iterate (N : ℕ) : ∀ f : G.O,
    filtration ρ (supNorm (f : series j P)) (p ^ N) (residueFirstFactor G hρ0 hρ1 hδ hd f - residueSecondFactor G hρ0 hρ1 hδ hd f) := by
  have hp := (Fact.out : p.Prime)
  haveI := charP_residueField G
  haveI : CharP (series j G.E) p := charP_of_injective_ringHom (f := (C : G.E →+* series j G.E))
    (fun a b h => by simpa using congrArg (constantCoeff (σ := Fin j) (R := G.E)) h) p
  induction N with
  | zero => intro f; simpa using eq_at_basePoint G hρ0 hρ1 hδ hd f
  | succ N ih =>
    intro f
    have hfb : IsBounded (f : series j P) := (G.O_eq _).1 f.2
    have e : residueFirstFactor G hρ0 hρ1 hδ hd f - residueSecondFactor G hρ0 hρ1 hδ hd f =
        ∑ K : Fin j → Fin p, residueSecondFactor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) *
          (residueFirstFactor G hρ0 hρ1 hδ hd ⟨fieldGenerator (f : series j P) K, (G.O_eq _).mpr (valuation_coeff_bounded hfb K)⟩ -
            residueSecondFactor G hρ0 hρ1 hδ hd ⟨fieldGenerator (f : series j P) K, (G.O_eq _).mpr (valuation_coeff_bounded hfb K)⟩) ^ p := by
      conv_lhs => rw [exists_decomposition_integral G f]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, eqOn_ball G hρ0 hρ1 hδ hd, ← mul_sub, sub_pow_char]
    rw [e]
    refine filtration.sum (supNorm_nonneg _) hρ0 _ _ fun K _ => ?_
    have hgb : IsBounded (fieldGenerator (f : series j P) K) := valuation_coeff_bounded hfb K
    have h1 := mem_filtration G hρ0 hρ1 hδ hd K
    have h2 := (ih ⟨fieldGenerator (f : series j P) K, (G.O_eq _).mpr hgb⟩).pow hρ0 hρ1.le (supNorm_nonneg _) p
    have h3 := h1.mul h2 hρ0 hρ1.le zero_le_one (pow_nonneg (supNorm_nonneg _) p)
    rw [one_mul, zero_add, ← pow_succ] at h3
    refine h3.mono_const hρ0 ?_
    show supNorm (fieldGenerator (f : series j P) K) ^ p ≤ _
    rw [← supNorm_pow hgb p]; exact supNorm_le_of_mem_ball hfb K

lemma evalAt_eq (f : G.O) : residueFirstFactor G hρ0 hρ1 hδ hd f = residueSecondFactor G hρ0 hρ1 hδ hd f := by
  have hp := (Fact.out : p.Prime)
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_filtration (C := supNorm (f : series j P)) (fun N => ?_) hρ0 hρ1
  exact (norm_sub_lt_of_iterate G hρ0 hρ1 hδ hd N f).mono_index hρ0 hρ1.le (supNorm_nonneg _)
    (Nat.lt_pow_self hp.one_lt).le

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension

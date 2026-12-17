import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralBasis
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

lemma degree_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have := hB.coeff_spec (hasBoundedCoeffs_one (σ := Fin j) (E := P))
    simp at this
  · exact h

lemma one_eq : (1 : series j P) = ∑ i, subst w (coeff hB 1 i) * bas i := hB.coeff_spec hasBoundedCoeffs_one

lemma supNorm_expansion_le (i : Fin d) : supNorm (coeff hB 1 i) ≤ 1 := by
  have := hB.orth _ (hB.coeff_bounded 1) i
  rwa [← hB.one_eq, supNorm_one] at this

lemma exists_expansion : ∃ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (coeff hB 1 l) ∧ ‖constantCoeff (coeff hB 1 l)‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hB.degree_pos⟩, Finset.mem_univ _⟩
  have h1 := congrArg constantCoeff hB.one_eq
  rw [_root_.map_one, _root_.map_sum] at h1
  obtain ⟨l, -, hl⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => constantCoeff (subst w (coeff hB 1 i) * bas i))
  rw [← h1, norm_one, _root_.map_mul, hB.map_isConstant, norm_mul] at hl
  have hb : ‖constantCoeff (bas l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hB.int l 0
  have hE : ‖constantCoeff (coeff hB 1 l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (norm_coeff_le_supNorm (hB.coeff_bounded 1 l) 0).trans (hB.supNorm_expansion_le l)
  have heq : ‖constantCoeff (coeff hB 1 l)‖ = 1 := by
    refine le_antisymm hE ?_
    calc (1 : ℝ) ≤ _ := hl
      _ ≤ ‖constantCoeff (coeff hB 1 l)‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := mul_one _
  refine ⟨l, ⟨?_, fun I => ?_⟩, heq⟩
  · intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  · rw [heq]; exact (norm_coeff_le_supNorm (hB.coeff_bounded 1 l) I).trans (hB.supNorm_expansion_le l)

theorem supNorm_map {g : series j P} (hg : IsBounded g) : supNorm (subst w g) = supNorm g := by
  refine le_antisymm (hB.supNorm_map_le hg) ?_
  obtain ⟨l, hl, hl1⟩ := hB.exists_expansion
  have hc := hB.coeff_map_mul hg (hasBoundedCoeffs_one (σ := Fin j) (E := P))
  have hsp := hB.coeff_spec (hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_map hg) (hasBoundedCoeffs_one (σ := Fin j) (E := P)))
  rw [hc] at hsp
  have ho := hB.orth (fun i => g * coeff hB 1 i) (fun i => hasBoundedCoeffs_mul hg (hB.coeff_bounded 1 i)) l
  rw [← hsp, mul_one, supNorm_mul hg (hB.coeff_bounded 1 l), Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.supNorm_const hl, hl1,
    mul_one] at ho
  exact ho

lemma map_injective {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) (h : subst w f = subst w g) : f = g := by
  have := hB.supNorm_map (hasBoundedCoeffs_sub hf hg)
  rw [hB.map_sub hf hg, h, sub_self, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub hf hg) this.symm)

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

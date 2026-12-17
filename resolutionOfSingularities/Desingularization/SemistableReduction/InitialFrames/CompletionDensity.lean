import Desingularization.SemistableReduction.InitialFrames.CompletionGenerators
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesFields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma norm_pow_le_norm_sumMonomialPowCompletion_toCompletion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (τ ⊕ σ → Fin p) → boundedSeriesSubring σ N)
    (J : τ ⊕ σ → Fin p) : ‖toCompletion σ N (a J)‖ ^ p ≤ ‖sumMonomialPowCompletion σ N p u (fun I => toCompletion σ N (a I))‖ := by
  rw [sumMonomialPowCompletion_toCompletion, norm_toCompletion, norm_toCompletion]
  have h := (isBdd_and_supNorm_pow_le_sumMonomialPow hu (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N))
    (isBdd_sumMonomialPow u _ fun _ _ => isBdd_coe _) (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m))).2
  have hJ : Sum.elim (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m)) = J :=
    Sum.elim_comp_inl_inr J
  rw [hJ] at h
  exact h

lemma fractionFieldToCompletion_algebraMap (f : boundedSeriesSubring σ N) : fractionFieldToCompletion σ N (algebraMap (boundedSeriesSubring σ N) (BoundedSeriesFractionField σ N) f) = toCompletion σ N f := rfl

lemma norm_pow_le_norm_sumMonomialPowCompletion_fractionField {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : (τ ⊕ σ → Fin p) → BoundedSeriesFractionField σ N)
    (J : τ ⊕ σ → Fin p) : ‖fractionFieldToCompletion σ N (x J)‖ ^ p ≤ ‖sumMonomialPowCompletion σ N p u (fun I => fractionFieldToCompletion σ N (x I))‖ := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (boundedSeriesSubring σ N)) Finset.univ x
  choose y hy using fun I => hd I (Finset.mem_univ I)
  have hd0 : algebraMap (boundedSeriesSubring σ N) (BoundedSeriesFractionField σ N) (d : boundedSeriesSubring σ N) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hz0 : toCompletion σ N (d : boundedSeriesSubring σ N) ≠ 0 := by
    rw [← fractionFieldToCompletion_algebraMap]; exact (map_ne_zero (fractionFieldToCompletion σ N)).2 hd0
  have hx : ∀ I, fractionFieldToCompletion σ N (x I) = toCompletion σ N (y I) * (toCompletion σ N (d : boundedSeriesSubring σ N))⁻¹ := by
    intro I
    rw [eq_mul_inv_iff_mul_eq₀ hz0, ← fractionFieldToCompletion_algebraMap, ← fractionFieldToCompletion_algebraMap, ← map_mul, hy I, Algebra.smul_def,
      mul_comm]
  simp_rw [hx]
  rw [sumMonomialPowCompletion_mul_right, norm_mul, norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_pow_le_norm_sumMonomialPowCompletion_toCompletion hu y J) (pow_nonneg (norm_nonneg _) _)

lemma denseRange_fractionFieldToCompletion : DenseRange (fractionFieldToCompletion σ N) := by
  have : Set.range (fractionFieldToCompletion σ N) = Set.range ((↑) : WithAbs (supAbsoluteValue σ N) → CompletedField σ N) := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨WithAbs.ofAbs y, rfl⟩
  show Dense (Set.range _)
  rw [this]; exact UniformSpace.Completion.denseRange_coe

lemma continuous_sumMonomialPowCompletion (u : τ → N) : Continuous (sumMonomialPowCompletion σ N p u) := by
  unfold sumMonomialPowCompletion
  exact continuous_finsetSum _ fun I _ => continuous_const.mul ((continuous_apply I).pow p)

lemma norm_pow_le_norm_sumMonomialPowCompletion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (τ ⊕ σ → Fin p) → CompletedField σ N)
    (J : τ ⊕ σ → Fin p) : ‖a J‖ ^ p ≤ ‖sumMonomialPowCompletion σ N p u a‖ := by
  have hd : DenseRange (Pi.map fun _ : τ ⊕ σ → Fin p => fractionFieldToCompletion σ N) :=
    DenseRange.piMap fun _ => denseRange_fractionFieldToCompletion
  refine hd.induction_on (p := fun a => ‖a J‖ ^ p ≤ ‖sumMonomialPowCompletion σ N p u a‖) a ?_ ?_
  · exact isClosed_le (((continuous_apply J).norm).pow p) (continuous_sumMonomialPowCompletion u).norm
  · intro x; exact norm_pow_le_norm_sumMonomialPowCompletion_fractionField hu x J

lemma sumMonomialPowCompletion_sub (u : τ → N) (a b : (τ ⊕ σ → Fin p) → CompletedField σ N) :
    sumMonomialPowCompletion σ N p u (a - b) = sumMonomialPowCompletion σ N p u a - sumMonomialPowCompletion σ N p u b := by
  have := charP_completedField (σ := σ) (N := N) (p := p)
  simp only [sumMonomialPowCompletion, Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]

lemma sumMonomialPowCompletion_zero (u : τ → N) : sumMonomialPowCompletion σ N p u 0 = 0 := by
  simp [sumMonomialPowCompletion, zero_pow hp.out.ne_zero]

end
end Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesFields

import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesEmbedding
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma norm_comparisonMap_embedding {u : τ → N} (hu : IsOrthogonalBasis p u) (a : (τ ⊕ σ → Fin p) → BoundedIntegers σ N)
    (J : τ ⊕ σ → Fin p) : ‖zeta σ N (a J)‖ ^ p ≤ ‖phi σ N p u (fun I => zeta σ N (a I))‖ := by
  rw [comparisonMap_embedding, norm_embedding, norm_embedding]
  have h := (norm_pow_le_series hu (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N))
    (isBounded_seriesSupport u _ fun _ _ => hasBoundedCoeffs_coe _) (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m))).2
  have hJ : Sum.elim (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m)) = J := Sum.elim_comp_inl_inr J
  rw [hJ] at h
  exact h

lemma embedding_algebraMap (f : BoundedIntegers σ N) : zetaInField σ N (algebraMap (BoundedIntegers σ N) (IntegerRing σ N) f) = zeta σ N f := rfl

lemma norm_comparisonMap_field {u : τ → N} (hu : IsOrthogonalBasis p u) (x : (τ ⊕ σ → Fin p) → IntegerRing σ N)
    (J : τ ⊕ σ → Fin p) : ‖zetaInField σ N (x J)‖ ^ p ≤ ‖phi σ N p u (fun I => zetaInField σ N (x I))‖ := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (BoundedIntegers σ N)) Finset.univ x
  choose y hy using fun I => hd I (Finset.mem_univ I)
  have hd0 : algebraMap (BoundedIntegers σ N) (IntegerRing σ N) (d : BoundedIntegers σ N) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hz0 : zeta σ N (d : BoundedIntegers σ N) ≠ 0 := by
    rw [← embedding_algebraMap]; exact (map_ne_zero (zetaInField σ N)).2 hd0
  have hx : ∀ I, zetaInField σ N (x I) = zeta σ N (y I) * (zeta σ N (d : BoundedIntegers σ N))⁻¹ := by
    intro I
    rw [eq_mul_inv_iff_mul_eq₀ hz0, ← embedding_algebraMap, ← embedding_algebraMap, ← map_mul, hy I, Algebra.smul_def,
      mul_comm]
  simp_rw [hx]
  rw [comparisonMap_smul, norm_mul, norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_comparisonMap_embedding hu y J) (pow_nonneg (norm_nonneg _) _)

lemma denseRange_embedding_field : DenseRange (zetaInField σ N) := by
  have : Set.range (zetaInField σ N) = Set.range ((↑) : WithAbs (absValue σ N) → SeriesField σ N) := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨WithAbs.ofAbs y, rfl⟩
  show Dense (Set.range _)
  rw [this]; exact UniformSpace.Completion.denseRange_coe

lemma continuous_comparisonMap (u : τ → N) : Continuous (phi σ N p u) := by
  unfold phi
  exact continuous_finsetSum _ fun I _ => continuous_const.mul ((continuous_apply I).pow p)

lemma norm_comparisonMap {u : τ → N} (hu : IsOrthogonalBasis p u) (a : (τ ⊕ σ → Fin p) → SeriesField σ N)
    (J : τ ⊕ σ → Fin p) : ‖a J‖ ^ p ≤ ‖phi σ N p u a‖ := by
  have hd : DenseRange (Pi.map fun _ : τ ⊕ σ → Fin p => zetaInField σ N) :=
    DenseRange.piMap fun _ => denseRange_embedding_field
  refine hd.induction_on (p := fun a => ‖a J‖ ^ p ≤ ‖phi σ N p u a‖) a ?_ ?_
  · exact isClosed_le (((continuous_apply J).norm).pow p) (continuous_comparisonMap u).norm
  · intro x; exact norm_comparisonMap_field hu x J

lemma comparisonMap_sub (u : τ → N) (a b : (τ ⊕ σ → Fin p) → SeriesField σ N) :
    phi σ N p u (a - b) = phi σ N p u a - phi σ N p u b := by
  have := charP_residueField (σ := σ) (N := N) (p := p)
  simp only [phi, Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]

lemma comparisonMap_zero (u : τ → N) : phi σ N p u 0 = 0 := by
  simp [phi, zero_pow hp.out.ne_zero]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields

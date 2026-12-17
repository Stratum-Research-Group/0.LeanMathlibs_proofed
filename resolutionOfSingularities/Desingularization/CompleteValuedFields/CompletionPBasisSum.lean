import Desingularization.MathlibCompat.RingHom
import Desingularization.CompleteValuedFields.SeriesPBasisSum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

noncomputable def boundedX (m : Fin j) : boundedSeries (Fin j) P := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def coordInCompletion (m : Fin j) : CompletedBoundedSeriesField j P := boundedSeriesToCompletion j P (boundedX m)

variable (j P p) in
lemma charP_completedBoundedSeriesField : CharP (CompletedBoundedSeriesField j P) p :=
  charP_of_injective_ringHom (f := (boundedSeriesToCompletion j P).comp (algebraMap P (boundedSeries (Fin j) P)))
    (RingHom.injective _) p

lemma norm_coordInCompletion_le_one (m : Fin j) : ‖(coordInCompletion m : CompletedBoundedSeriesField j P)‖ ≤ 1 := by
  rw [coordInCompletion, norm_boundedSeriesToCompletion]; exact (supNorm_X m).le

variable (p) in
noncomputable def completionPBasisSum (a : (Fin j → Fin p) → CompletedBoundedSeriesField j P) : CompletedBoundedSeriesField j P :=
  ∑ I, (∏ m, (coordInCompletion m : CompletedBoundedSeriesField j P) ^ (I m : ℕ)) * a I ^ p

lemma norm_prod_coordInCompletion_pow_le_one (I : Fin j → Fin p) : ‖∏ m, (coordInCompletion m : CompletedBoundedSeriesField j P) ^ (I m : ℕ)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coordInCompletion_le_one m)

lemma boundedSeriesToCompletion_seriesPBasisSum (x : (Fin j → Fin p) → boundedSeries (Fin j) P) :
    boundedSeriesToCompletion j P ⟨seriesPBasisSum fun I => (x I : Polydisc.PolydiscSeries j P), hasBoundedCoeffs_seriesPBasisSum fun I => mem_boundedSeries.1 (x I).2⟩ =
      completionPBasisSum p fun I => boundedSeriesToCompletion j P (x I) := by
  have : (⟨seriesPBasisSum fun I => (x I : Polydisc.PolydiscSeries j P), hasBoundedCoeffs_seriesPBasisSum fun I => mem_boundedSeries.1 (x I).2⟩ : boundedSeries (Fin j) P) =
      ∑ I, (∏ m, (boundedX m : boundedSeries (Fin j) P) ^ (I m : ℕ)) * x I ^ p := by
    apply Subtype.ext
    simp only [seriesPBasisSum, monomialX]
    push_cast
    rfl
  rw [this, completionPBasisSum, (boundedSeriesToCompletion j P).map_finsetSum]
  simp only [map_mul, map_pow, map_prod]
  rfl

lemma completionPBasisSum_sub (a b : (Fin j → Fin p) → CompletedBoundedSeriesField j P) : completionPBasisSum p a - completionPBasisSum p b = completionPBasisSum p (a - b) := by
  have := charP_completedBoundedSeriesField j P p
  simp only [completionPBasisSum, ← Finset.sum_sub_distrib, ← mul_sub, Pi.sub_apply, sub_pow_char]

lemma norm_eq_of_norm_sub_lt {E : Type*} [NormedField E] [IsUltrametricDist E] {x y : E}
    (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max x (y - x)
    rw [add_sub_cancel, norm_sub_rev y x] at this
    exact this.trans (max_le le_rfl h.le)
  · have := IsUltrametricDist.norm_add_le_max y (x - y)
    rw [add_sub_cancel] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h)

lemma norm_div_pow_le_norm_completionPBasisSum (x : (Fin j → Fin p) → boundedSeries (Fin j) P) (b : boundedSeries (Fin j) P) (hb : b ≠ 0)
    (J : Fin j → Fin p) :
    ‖boundedSeriesToCompletion j P (x J) / boundedSeriesToCompletion j P b‖ ^ p ≤ ‖completionPBasisSum p fun I => boundedSeriesToCompletion j P (x I) / boundedSeriesToCompletion j P b‖ := by
  have hbn : ‖boundedSeriesToCompletion j P b‖ ≠ 0 := by
    rw [norm_boundedSeriesToCompletion]; exact (supNorm_pos b.2 fun h => hb (Subtype.ext h)).ne'
  have e : (completionPBasisSum p fun I => boundedSeriesToCompletion j P (x I) / boundedSeriesToCompletion j P b) = (completionPBasisSum p fun I => boundedSeriesToCompletion j P (x I)) /
      boundedSeriesToCompletion j P b ^ p := by
    simp only [completionPBasisSum, div_pow, Finset.sum_div, mul_div_assoc]
  rw [e, ← boundedSeriesToCompletion_seriesPBasisSum, norm_div, norm_div, norm_pow, div_pow]
  simp only [norm_boundedSeriesToCompletion]
  exact div_le_div_of_nonneg_right (supNorm_pow_le_seriesPBasisSum (fun I => mem_boundedSeries.1 (x I).2) J)
    (pow_nonneg (supNorm_nonneg _) _)

theorem norm_pow_le_norm_completionPBasisSum (a : (Fin j → Fin p) → CompletedBoundedSeriesField j P) (J : Fin j → Fin p) : ‖a J‖ ^ p ≤ ‖completionPBasisSum p a‖ := by
  have hp := (Fact.out : p.Prime)
  by_cases h0 : a J = 0
  · rw [h0, norm_zero, zero_pow hp.ne_zero]; exact norm_nonneg _
  set r := ‖a J‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 h0
  by_contra hlt
  push Not at hlt
  choose y hy using fun I => (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := BoundedSeriesFractionField j P))) (a I) r hr0
  obtain ⟨⟨b, hbmem⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (boundedSeries (Fin j) P)) y
  choose x hx using hb
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
  have hbK : algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbmem
  have hyI : ∀ I, ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) = boundedSeriesToCompletion j P (x I) / boundedSeriesToCompletion j P b := by
    intro I
    have e1 : y I = algebraMap _ (BoundedSeriesFractionField j P) (x I) / algebraMap _ (BoundedSeriesFractionField j P) b := by
      rw [eq_div_iff hbK, hx I, Algebra.smul_def, mul_comm]
    rw [e1]
    exact map_div₀ (UniformSpace.Completion.coeRingHom (α := BoundedSeriesFractionField j P)) _ _
  have key := norm_div_pow_le_norm_completionPBasisSum x b hb0 J
  rw [← hyI J] at key
  simp only [← hyI] at key
  have hyJ : ‖((y J : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)‖ = r := norm_eq_of_norm_sub_lt (by
    rw [← dist_eq_norm]; exact hy J)
  rw [hyJ] at key
  have hdiff : ‖completionPBasisSum p a - completionPBasisSum p fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)‖ < r ^ p := by
    rw [completionPBasisSum_sub, completionPBasisSum]
    obtain ⟨I₀, -, hI₀⟩ := Finset.univ.exists_max_image
      (fun I => ‖(a - fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) I‖) ⟨J, Finset.mem_univ _⟩
    have hlt0 : ‖(a - fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) I₀‖ < r := by
      simp only [Pi.sub_apply]; rw [← dist_eq_norm]; exact hy I₀
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg (norm_nonneg _) p) fun I _ => ?_) (pow_lt_pow_left₀ hlt0 (norm_nonneg _)
        hp.ne_zero)
    rw [norm_mul, norm_pow]
    calc _ ≤ 1 * ‖(a - fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) I‖ ^ p :=
          mul_le_mul (norm_prod_coordInCompletion_pow_le_one I) le_rfl (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖(a - fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) I‖ ^ p := one_mul _
      _ ≤ ‖(a - fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) I₀‖ ^ p :=
          pow_le_pow_left₀ (norm_nonneg _) (hI₀ I (Finset.mem_univ _)) p
  have := IsUltrametricDist.norm_add_le_max (completionPBasisSum p a) (-(completionPBasisSum p a - completionPBasisSum p fun I =>
    ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)))
  have e3 : completionPBasisSum p a + -(completionPBasisSum p a - completionPBasisSum p fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P)) =
      completionPBasisSum p fun I => ((y I : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) := by ring
  rw [e3, norm_neg] at this
  have := key.trans this
  rcases le_max_iff.1 this with h | h
  · exact absurd hlt (not_lt.2 h)
  · exact absurd hdiff (not_lt.2 h)

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

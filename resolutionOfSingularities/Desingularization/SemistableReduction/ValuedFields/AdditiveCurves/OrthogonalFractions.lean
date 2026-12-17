import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesExpansion
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

noncomputable def boundedX (m : Fin j) : bounded (Fin j) P := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def unitMap (m : Fin j) : ExtensionField j P := psi j P (boundedX m)

variable (j P p) in
lemma charP_field : CharP (ExtensionField j P) p :=
  charP_of_injective_ringHom (f := (psi j P).comp (algebraMap P (bounded (Fin j) P)))
    (RingHom.injective _) p

lemma norm_unit_le (m : Fin j) : ‖(unitMap m : ExtensionField j P)‖ ≤ 1 := by
  rw [unitMap, norm_inverseMap]
  exact (supNorm_X m).le

variable (p) in
noncomputable def supportSet (a : (Fin j → Fin p) → ExtensionField j P) : ExtensionField j P :=
  ∑ I, (∏ m, (unitMap m : ExtensionField j P) ^ (I m : ℕ)) * a I ^ p

lemma norm_monomial_le (I : Fin j → Fin p) : ‖∏ m, (unitMap m : ExtensionField j P) ^ (I m : ℕ)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_unit_le m)

lemma psi_series (x : (Fin j → Fin p) → bounded (Fin j) P) :
    psi j P ⟨functionFamily fun I => (x I : GlobalFrames.series j P), hasBoundedCoeffs_series fun I => mem_bounded.1 (x I).2⟩ =
      supportSet p fun I => psi j P (x I) := by
  have : (⟨functionFamily fun I => (x I : GlobalFrames.series j P), hasBoundedCoeffs_series fun I => mem_bounded.1 (x I).2⟩ : bounded (Fin j) P) =
      ∑ I, (∏ m, (boundedX m : bounded (Fin j) P) ^ (I m : ℕ)) * x I ^ p := by
    apply Subtype.ext
    simp only [functionFamily, mulX]
    push_cast
    rfl
  rw [this, supportSet, RingHom.map_finsetSum]
  simp only [map_mul, map_pow, map_prod]
  rfl

lemma sub_mem_span (a b : (Fin j → Fin p) → ExtensionField j P) : supportSet p a - supportSet p b = supportSet p (a - b) := by
  have := charP_field j P p
  simp only [supportSet, ← Finset.sum_sub_distrib, ← mul_sub, Pi.sub_apply, sub_pow_char]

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

lemma isOrthogonal_fraction (x : (Fin j → Fin p) → bounded (Fin j) P) (b : bounded (Fin j) P) (hb : b ≠ 0)
    (J : Fin j → Fin p) :
    ‖psi j P (x J) / psi j P b‖ ^ p ≤ ‖supportSet p fun I => psi j P (x I) / psi j P b‖ := by
  have hbn : ‖psi j P b‖ ≠ 0 := by
    rw [norm_inverseMap]
    exact (supNorm_pos b.2 fun h => hb (Subtype.ext h)).ne'
  have e : (supportSet p fun I => psi j P (x I) / psi j P b) = (supportSet p fun I => psi j P (x I)) /
      psi j P b ^ p := by
    simp only [supportSet, div_pow, Finset.sum_div, mul_div_assoc]
  rw [e, ← psi_series, norm_div, norm_div, norm_pow, div_pow]
  simp only [norm_inverseMap]
  exact div_le_div_of_nonneg_right (sup_pow_le_series (fun I => mem_bounded.1 (x I).2) J)
    (pow_nonneg (supNorm_nonneg _) _)

theorem isOrthogonal (a : (Fin j → Fin p) → ExtensionField j P) (J : Fin j → Fin p) : ‖a J‖ ^ p ≤ ‖supportSet p a‖ := by
  have hp := (Fact.out : p.Prime)
  by_cases h0 : a J = 0
  · rw [h0, norm_zero, zero_pow hp.ne_zero]
    exact norm_nonneg _
  set r := ‖a J‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 h0
  by_contra hlt
  push Not at hlt
  choose y hy using fun I => (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := BaseField j P))) (a I) r hr0
  obtain ⟨⟨b, hbmem⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (bounded (Fin j) P)) y
  choose x hx using hb
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
  have hbK : algebraMap (bounded (Fin j) P) (BaseField j P) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbmem
  have hyI : ∀ I, ((y I : BaseField j P) : ExtensionField j P) = psi j P (x I) / psi j P b := by
    intro I
    have e1 : y I = algebraMap _ (BaseField j P) (x I) / algebraMap _ (BaseField j P) b := by
      rw [eq_div_iff hbK, hx I, Algebra.smul_def, mul_comm]
    rw [e1]
    exact map_div₀ (UniformSpace.Completion.coeRingHom (α := BaseField j P)) _ _
  have key := isOrthogonal_fraction x b hb0 J
  rw [← hyI J] at key
  simp only [← hyI] at key
  have hyJ : ‖((y J : BaseField j P) : ExtensionField j P)‖ = r := norm_eq_of_norm_sub_lt (by
    rw [← dist_eq_norm]
    exact hy J)
  rw [hyJ] at key
  have hdiff : ‖supportSet p a - supportSet p fun I => ((y I : BaseField j P) : ExtensionField j P)‖ < r ^ p := by
    rw [sub_mem_span, supportSet]
    obtain ⟨I₀, -, hI₀⟩ := Finset.univ.exists_max_image
      (fun I => ‖(a - fun I => ((y I : BaseField j P) : ExtensionField j P)) I‖) ⟨J, Finset.mem_univ _⟩
    have hlt0 : ‖(a - fun I => ((y I : BaseField j P) : ExtensionField j P)) I₀‖ < r := by
      simp only [Pi.sub_apply]
      rw [← dist_eq_norm]
      exact hy I₀
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg (norm_nonneg _) p) fun I _ => ?_) (pow_lt_pow_left₀ hlt0 (norm_nonneg _)
        hp.ne_zero)
    rw [norm_mul, norm_pow]
    calc _ ≤ 1 * ‖(a - fun I => ((y I : BaseField j P) : ExtensionField j P)) I‖ ^ p :=
          mul_le_mul (norm_monomial_le I) le_rfl (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖(a - fun I => ((y I : BaseField j P) : ExtensionField j P)) I‖ ^ p := one_mul _
      _ ≤ ‖(a - fun I => ((y I : BaseField j P) : ExtensionField j P)) I₀‖ ^ p :=
          pow_le_pow_left₀ (norm_nonneg _) (hI₀ I (Finset.mem_univ _)) p
  have := IsUltrametricDist.norm_add_le_max (supportSet p a) (-(supportSet p a - supportSet p fun I =>
    ((y I : BaseField j P) : ExtensionField j P)))
  have e3 : supportSet p a + -(supportSet p a - supportSet p fun I => ((y I : BaseField j P) : ExtensionField j P)) =
      supportSet p fun I => ((y I : BaseField j P) : ExtensionField j P) := by ring
  rw [e3, norm_neg] at this
  have := key.trans this
  rcases le_max_iff.1 this with h | h
  · exact absurd hlt (not_lt.2 h)
  · exact absurd hdiff (not_lt.2 h)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion

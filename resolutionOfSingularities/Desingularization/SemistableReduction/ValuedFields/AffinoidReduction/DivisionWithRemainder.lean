import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def IsFree (a : Fin j) (f : series j P) : Prop := ∀ I : Fin j →₀ ℕ, I a ≠ 0 → coeff I f = 0

noncomputable def boundedRing (a : Fin j) (b : P) (f : series j P) : series j P :=
  fun I => if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0

noncomputable def divisorBound (a : Fin j) (b : P) (f : series j P) : series j P :=
  fun I => ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k

lemma coeff_remainder (a : Fin j) (b : P) (f : series j P) (I : Fin j →₀ ℕ) : coeff I (boundedRing a b f) =
    if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0 := rfl

lemma coeff_quotient (a : Fin j) (b : P) (f : series j P) (I : Fin j →₀ ℕ) : coeff I (divisorBound a b f) =
    ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := rfl

lemma summable {f : series j P} (hf : IsBounded f) {b : P} (hb : ‖b‖ < 1) (c : ℕ → Fin j →₀ ℕ) :
    Summable (fun k => coeff (c k) f * b ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f)) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_le_supNorm hf _) (by positivity)

lemma norm_tsum_le {f : series j P} (hf : IsBounded f) {b : P} (hb : ‖b‖ ≤ 1) (c : ℕ → Fin j →₀ ℕ) :
    ‖∑' k, coeff (c k) f * b ^ k‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  refine norm_tsum_le_of_le (supNorm_nonneg f) (fun k => ?_)
  rw [norm_mul, norm_pow]
  calc ‖coeff (c k) f‖ * ‖b‖ ^ k ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f * 1 :=
        mul_le_mul (norm_coeff_le_supNorm hf _) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) (supNorm_nonneg f)
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := mul_one _

lemma bddAbove_norm_remainder {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖coeff I (boundedRing a b f)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  rw [coeff_remainder]
  split_ifs
  · exact norm_tsum_le hf hb _
  · simpa using supNorm_nonneg f

lemma bdd_remainder {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    IsBounded (boundedRing a b f) :=
  ⟨_, bddAbove_norm_remainder hf a hb⟩

lemma supNorm_remainder_le {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (boundedRing a b f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := supNorm_le (supNorm_nonneg f) (bddAbove_norm_remainder hf a hb)

lemma bdd_quotient {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    IsBounded (divisorBound a b f) :=
  ⟨_, fun I => by rw [coeff_quotient]; exact norm_tsum_le hf hb _⟩

lemma supNorm_quotient_le {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (divisorBound a b f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  supNorm_le (supNorm_nonneg f) (fun I => by rw [coeff_quotient]; exact norm_tsum_le hf hb _)

lemma freeTerm_remainder (a : Fin j) (b : P) (f : series j P) : IsFree a (boundedRing a b f) := by
  intro I hI
  rw [coeff_remainder, if_neg hI]

lemma tsum_shift {f : series j P} (hf : IsBounded f) {b : P} (hb : ‖b‖ < 1) (I : Fin j →₀ ℕ)
    (a : Fin j) :
    ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k =
      coeff I f + b * ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := by
  rw [(summable hf hb _).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Finsupp.single_zero, add_zero, pow_zero, mul_one]
  congr 1; congr 1; funext k; ring

theorem quotient_mul_add_remainder {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    f = boundedRing a b f + (X a - C b) * divisorBound a b f := by
  ext I
  rw [map_add, sub_mul, map_sub, coeff_C_mul, X_def, coeff_monomial_mul, coeff_remainder, coeff_quotient]
  by_cases hI : I a = 0
  · have hle : ¬ Finsupp.single a 1 ≤ I := fun h => by
      have := h a; simp [hI] at this
    rw [if_pos hI, if_neg hle, coeff_quotient, tsum_shift hf hb]
    ring
  · have hle : Finsupp.single a 1 ≤ I := fun m => by
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    have key : ∀ k : ℕ,
        I - Finsupp.single a 1 + Finsupp.single a (k + 1) = I + Finsupp.single a k := by
      intro k; ext m
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    rw [if_neg hI, if_pos hle, one_mul, coeff_quotient]
    simp only [key]
    rw [tsum_shift hf hb]
    ring

lemma mem_domain_update {x : Fin j → P} (hx : IsInDomain x) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    IsInDomain (Function.update x a b) := by
  intro m
  rcases eq_or_ne m a with rfl | h
  · simpa using hb
  · rw [Function.update_of_ne h]; exact hx m

lemma eval_freeTerm {a : Fin j} {f : series j P} (hF : IsFree a f) {x x' : Fin j → P}
    (h : ∀ m, m ≠ a → x m = x' m) : evalAt x f = evalAt x' f := by
  unfold evalAt
  congr 1; funext I
  by_cases hc : coeff I f = 0
  · simp [hc]
  · have hIa : I a = 0 := by
      by_contra h'; exact hc (hF I h')
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro m hm
    have : m ≠ a := by
      rintro rfl; exact (Finsupp.mem_support_iff.1 hm) hIa
    show x m ^ I m = x' m ^ I m
    rw [h m this]

theorem eval_remainder {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ < 1)
    {x : Fin j → P} (hx : IsInDomain x) : evalAt x (boundedRing a b f) = evalAt (Function.update x a b) f := by
  have hy := mem_domain_update hx a hb
  conv_rhs => rw [quotient_mul_add_remainder hf a hb]
  rw [eval_add hy (bdd_remainder hf a hb.le)
      (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub (hasBoundedCoeffs_X a) (hasBoundedCoeffs_C b)) (bdd_quotient hf a hb.le)),
    eval_mul hy (hasBoundedCoeffs_sub (hasBoundedCoeffs_X a) (hasBoundedCoeffs_C b)) (bdd_quotient hf a hb.le),
    eval_sub hy (hasBoundedCoeffs_X a) (hasBoundedCoeffs_C b), eval_X, eval_C, Function.update_self, sub_self,
    zero_mul, add_zero]
  exact eval_freeTerm (freeTerm_remainder a b f) (fun m hm => by rw [Function.update_of_ne hm])

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

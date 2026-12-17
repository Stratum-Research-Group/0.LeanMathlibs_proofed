import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ProductCoefficientBounds
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MultivariateHensel
open MvPowerSeries Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

noncomputable def rescale (π : Q) (f : MvPowerSeries (Fin j) Q) : MvPowerSeries (Fin j) Q :=
  fun I => coeff I f * π ^ I.degree

lemma coeff_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (I : Fin j →₀ ℕ) :
    coeff I (rescale π f) = coeff I f * π ^ I.degree := rfl

lemma monotone_smul (π : Q) (y : Fin j → Q) (I : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => π * y m) I = π ^ I.degree * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial y I := by
  classical
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma evalAt_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (y : Fin j → Q) :
    evalAt y (rescale π f) = evalAt (fun m => π * y m) f := by
  simp only [eval_eq_tsum, coeff_rescale, monotone_smul]
  exact tsum_congr fun I => by ring

lemma partialDeriv_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (m : Fin j) :
    pairing m (rescale π f) = π • rescale π (pairing m f) := by
  ext I
  rw [coeff_smul, coeff_rescale, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_rescale, map_add,
    Finsupp.degree_single, pow_succ]
  ring

variable [IsUltrametricDist Q]

lemma isRestricted_rescale {π : Q} (hπ : ‖π‖ < 1) {f : MvPowerSeries (Fin j) Q} {B : ℝ}
    (hB : ∀ I, ‖coeff I f‖ ≤ B) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (rescale π f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|B| + 1) by positivity) hπ
  refine (finite_setOf_degree_le (σ := Fin j) N).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, coeff_rescale, norm_mul, norm_pow] at hI ⊢
  by_contra hlt; push_neg at hlt
  have h1 : ‖π‖ ^ I.degree ≤ ‖π‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hπ.le hlt.le
  have h2 : ‖coeff I f‖ * ‖π‖ ^ I.degree ≤ (|B| + 1) * ‖π‖ ^ N :=
    mul_le_mul ((hB I).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) h1
      (by positivity) (by positivity)
  have h3 : (|B| + 1) * ‖π‖ ^ N < ε := by
    rw [lt_div_iff₀ (by positivity)] at hN; linarith
  linarith

lemma norm_coeff_rescale_le {π : Q} (hπ : ‖π‖ ≤ 1) {f : MvPowerSeries (Fin j) Q} {B : ℝ}
    (hB : ∀ I, ‖coeff I f‖ ≤ B) (I : Fin j →₀ ℕ) : ‖coeff I (rescale π f)‖ ≤ B := by
  rw [coeff_rescale, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ)).trans (hB I)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

def boundedSubset (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (MvPowerSeries (Fin j) Q) where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f}
  mul_mem' := hasBoundedCoeffs_mul
  one_mem' := hasBoundedCoeffs_one
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  neg_mem' := hasBoundedCoeffs_neg

noncomputable def evalHom (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1) : boundedSubset j Q →+* Q where
  toFun f := evalAt z f.1
  map_one' := eval_one z
  map_mul' f g := eval_mul hz f.2 g.2
  map_zero' := eval_zero z
  map_add' f g := eval_add hz f.2 g.2

lemma evalAt_det {n : Type*} [Fintype n] [DecidableEq n] (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1)
    (A : Matrix n n (MvPowerSeries (Fin j) Q)) (hA : ∀ a b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (A a b)) :
    evalAt z A.det = (Matrix.of fun a b => evalAt z (A a b)).det := by
  let A' : Matrix n n (boundedSubset j Q) := Matrix.of fun a b => ⟨A a b, hA a b⟩
  have h1 : A = A'.map (boundedSubset j Q).subtype := by ext a b; rfl
  have h2 : (Matrix.of fun a b => evalAt z (A a b)) = A'.map (evalHom z hz) := by ext a b; rfl
  have h3 := RingHom.map_det (boundedSubset j Q).subtype A'
  have h4 := RingHom.map_det (evalHom z hz) A'
  rw [RingHom.mapMatrix_apply] at h3 h4
  rw [h2, ← h4, h1, ← h3]; rfl

lemma norm_evalAt_const {g : MvPowerSeries (Fin j) Q} (hg : GlobalFrames.IsLocallyConstant g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖evalAt z g‖ = ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hz
  have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hb' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g' := hasBoundedCoeffs_sub hb (hasBoundedCoeffs_C _)
  have hfil : filtration ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖evalAt z g'‖ < ‖constantCoeff g‖ :=
    (norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ hc.le hfil).trans_lt (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  have hsplit : evalAt z g = constantCoeff g + evalAt z g' := by
    rw [hg', eval_sub hz hb (hasBoundedCoeffs_C _), eval_C]; ring
  rw [hsplit, add_comm]
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail.ne).trans (max_eq_right htail.le)

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

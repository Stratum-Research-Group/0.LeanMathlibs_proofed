import Desingularization.SemistableReduction.PthRootSeries.CoeffNormOfRootProducts
import Desingularization.CompleteValuedFields.NewtonConvergence
open MvPowerSeries Filter Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

noncomputable def rescale (π : Q) (f : MvPowerSeries (Fin j) Q) : MvPowerSeries (Fin j) Q :=
  fun I => coeff I f * π ^ I.degree

lemma coeff_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (I : Fin j →₀ ℕ) :
    coeff I (rescale π f) = coeff I f * π ^ I.degree := rfl

lemma mono_const_mul (π : Q) (y : Fin j → Q) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => π * y m) I = π ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma evalAt_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (y : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum y (rescale π f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π * y m) f := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, coeff_rescale, mono_const_mul]
  exact tsum_congr fun I => by ring

lemma pd_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescale π f) = π • rescale π (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext I
  rw [coeff_smul, coeff_rescale, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_rescale, map_add,
    Finsupp.degree_single, pow_succ]
  ring

variable [IsUltrametricDist Q]

lemma isRestricted_rescale_of_coeff_bounded {π : Q} (hπ : ‖π‖ < 1) {f : MvPowerSeries (Fin j) Q} {B : ℝ}
    (hB : ∀ I, ‖coeff I f‖ ≤ B) : Desingularization.NonarchimedeanAnalysis.IsRestricted (rescale π f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|B| + 1) by positivity) hπ
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset fun I hI => ?_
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

def boundedSeriesSubring (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (MvPowerSeries (Fin j) Q) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

noncomputable def evalBoundedRingHom (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1) : boundedSeriesSubring j Q →+* Q where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum z f.1
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz f.2 g.2
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz f.2 g.2

lemma evalAt_det {n : Type*} [Fintype n] [DecidableEq n] (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1)
    (A : Matrix n n (MvPowerSeries (Fin j) Q)) (hA : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a b)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z A.det = (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum z (A a b)).det := by
  let A' : Matrix n n (boundedSeriesSubring j Q) := Matrix.of fun a b => ⟨A a b, hA a b⟩
  have h1 : A = A'.map (boundedSeriesSubring j Q).subtype := by ext a b; rfl
  have h2 : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum z (A a b)) = A'.map (evalBoundedRingHom z hz) := by ext a b; rfl
  have h3 := RingHom.map_det (boundedSeriesSubring j Q).subtype A'
  have h4 := RingHom.map_det (evalBoundedRingHom z hz) A'
  rw [RingHom.mapMatrix_apply] at h3 h4
  rw [h2, ← h4, h1, ← h3]; rfl

lemma norm_evalAt_eq_norm_constantCoeff {g : MvPowerSeries (Fin j) Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ = ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g'‖ < ‖constantCoeff g‖ :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ hc.le hfil).trans_lt (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum z g = constantCoeff g + Desingularization.NonarchimedeanAnalysis.evalTsum z g' := by
    rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  rw [hsplit, add_comm]
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail.ne).trans (max_eq_right htail.le)

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

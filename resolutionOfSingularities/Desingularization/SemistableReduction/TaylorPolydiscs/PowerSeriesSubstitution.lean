import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.SemistableReduction.TaylorPolydiscs.OrthonormalPowBasis
import Desingularization.CompleteValuedFields.IntegralSeries
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives

section
variable {j : ℕ} {E : Type u} [NormedField E]

lemma vanishesBelowDegree_zero (n : ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (0 : MvPowerSeries (Fin j) E) := fun _ _ => by simp

lemma vanishesBelowDegree_sum [IsUltrametricDist E] {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries (Fin j) E) (n : ℕ)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (f i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesBelowDegree_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma vanishesBelowDegree_one_iff (g : MvPowerSeries (Fin j) E) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g ↔ constantCoeff g = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h J hJ
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_forall_vanishesBelowDegree (g : MvPowerSeries (Fin j) E) (h : ∀ n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) : g = 0 := by
  ext J
  exact h (J.degree + 1) J (Nat.lt_succ_self _)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
  {j : ℕ}

lemma charP_mvPowerSeries : CharP (MvPowerSeries (Fin j) E) p :=
  charP_of_injective_ringHom (f := (C : E →+* MvPowerSeries (Fin j) E))
    (fun a b h => by simpa using congrArg constantCoeff h) p

theorem ringHom_ext_of_orthonormalPBasis {u : Fin j → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (φ₁ φ₂ : E →+* MvPowerSeries (Fin j) E)
    (h0 : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) (hu' : ∀ m, φ₁ (u m) = φ₂ (u m)) :
    φ₁ = φ₂ := by
  letI := charP_mvPowerSeries (j := j) (E := E) (p := p)
  have key : ∀ N x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (φ₁ x - φ₂ x) := by
    intro N
    induction N with
    | zero => intro x; rw [pow_zero, vanishesBelowDegree_one_iff, map_sub, h0, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hu.1 x
      have hm : ∀ I : Fin j → Fin p, φ₁ (∏ m, u m ^ (I m : ℕ)) = φ₂ (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp only [map_prod, map_pow, hu']
      have : φ₁ x - φ₂ x = ∑ I, φ₂ (∏ m, u m ^ (I m : ℕ)) * (φ₁ (a I) - φ₂ (a I)) ^ p := by
        rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hm, sub_pow_char, mul_sub]
      rw [this]
      refine vanishesBelowDegree_sum _ _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left ?_ _
      rw [pow_succ]
      exact (ih (a I)).pow p
  exact RingHom.ext fun x => sub_eq_zero.1 (by
    have h := eq_zero_of_forall_vanishesBelowDegree (φ₁ x - φ₂ x) fun n J hJ =>
      key n x J (lt_of_lt_of_le hJ (Nat.lt_pow_self hp.out.one_lt).le)
    exact h)

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma eq_zero_or_eq_single_of_degree_le_one {J : Fin j →₀ ℕ} (h : J.degree ≤ 1) : J = 0 ∨ ∃ b, J = Finsupp.single b 1 := by
  classical
  by_cases h0 : J = 0
  · exact Or.inl h0
  right
  obtain ⟨b, hb⟩ : ∃ b, J b ≠ 0 := by
    by_contra! hc
    exact h0 (Finsupp.ext hc)
  rw [Finsupp.degree_eq_sum] at h
  have hsum : ∑ i, J i = J b + ∑ i ∈ Finset.univ.erase b, J i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
  have hb1 : J b = 1 := by omega
  have hrest : ∑ i ∈ Finset.univ.erase b, J i = 0 := by omega
  refine ⟨b, Finsupp.ext fun c => ?_⟩
  by_cases hc : c = b
  · subst hc; simp [hb1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hc)]
    exact (Finset.sum_eq_zero_iff.1 hrest) c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)

variable {τ : Fin j → MvPowerSeries (Fin j) E}

lemma coeff_subst_eq_tsum (h0 : ∀ m, constantCoeff (τ m) = 0) (f : MvPowerSeries (Fin j) E)
    (J : Fin j →₀ ℕ) : coeff J (subst τ f) = ∑' I, coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]

lemma monomialSubst_single (m : Fin j) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single m 1) = τ m := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst
  rw [Finsupp.prod_single_index (by simp), pow_one]

lemma constantCoeff_subst_of_constantCoeff_zero (h0 : ∀ m, constantCoeff (τ m) = 0) (f : MvPowerSeries (Fin j) E) :
    constantCoeff (subst τ f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_tsum h0, tsum_eq_single 0]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_zero_one, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    have : 0 < I.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I 0 (by simpa using this), mul_zero]

lemma coeff_single_one_subst (h0 : ∀ m, constantCoeff (τ m) = 0) (f : MvPowerSeries (Fin j) E) (m : Fin j) :
    coeff (Finsupp.single m 1) (subst τ f) =
      ∑ b, coeff (Finsupp.single b 1) f * coeff (Finsupp.single m 1) (τ b) := by
  classical
  rw [coeff_subst_eq_tsum h0, tsum_eq_sum (s := insert 0 (Finset.univ.image fun b => Finsupp.single b 1))]
  · rw [Finset.sum_insert, Finset.sum_image]
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg (by simp), mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ => by rw [monomialSubst_single]
    · intro a _ b _ hab
      exact Finsupp.single_left_injective one_ne_zero hab
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro b hb
      exact Finsupp.single_ne_zero.2 one_ne_zero hb
  · intro I hI
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hI
    have : 1 < I.degree := by
      by_contra hc
      rcases eq_zero_or_eq_single_of_degree_le_one (not_lt.1 hc) with h | ⟨b, hb⟩
      · exact hI.1 h
      · exact hI.2 b hb.symm
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I _ (by simpa using this), mul_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives

import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Twist
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm IsOrthogonalBasis)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open PowerSeries

section
variable {A : Type u} [CommRing A] (ψ : A →+* PowerSeries A)

noncomputable def seriesSubstitution (s : A) : A →+* PowerSeries A := (rescale s).comp ψ

lemma coeff_psiSeries (s a : A) (n : ℕ) : coeff n (seriesSubstitution ψ s a) = s ^ n * coeff n (ψ a) := coeff_rescale _ _ _

variable (hconst : ∀ x, coeff 0 (ψ x) = x)
  (hiter : ∀ x l m, coeff l (ψ (coeff m (ψ x))) = ((l + m).choose l : A) * coeff (l + m) (ψ x))
include hconst hiter

lemma twist_inv_C {s t : A} (hs : ψ s = C s) (hst : s + t = 0) (a : A) :
    twist (seriesSubstitution ψ t) (seriesSubstitution ψ s a) = C a := by
  ext n
  rw [coeff_twist, coeff_C]
  have e1 : ∀ i ∈ Finset.range (n + 1), coeff (n - i) (seriesSubstitution ψ t (coeff i (seriesSubstitution ψ s a))) =
      coeff n (ψ a) * (s ^ i * t ^ (n - i) * (n.choose i : A)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [coeff_psiSeries, coeff_psiSeries, map_mul, map_pow, hs, ← map_pow, coeff_C_mul, hiter,
      Nat.sub_add_cancel hin, Nat.choose_symm hin]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← add_pow, hst]
  split_ifs with hn
  · subst hn; simp [hconst]
  · rw [zero_pow hn, mul_zero]

lemma twist_twist {s t : A} (hs : ψ s = C s) (hst : s + t = 0) (f : PowerSeries A) :
    twist (seriesSubstitution ψ t) (twist (seriesSubstitution ψ s) f) = f := by
  have hpoly : ∀ P : Polynomial A, twist (seriesSubstitution ψ t) (twist (seriesSubstitution ψ s) (P : PowerSeries A)) = P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [Polynomial.coe_add, ← twistHom_apply, ← twistHom_apply, map_add, map_add, twistHom_apply, twistHom_apply,
        twistHom_apply, twistHom_apply, hP, hQ]
    | monomial n a =>
      rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, twist_C_mul_X, ← twistHom_apply, map_mul, map_pow,
        twistHom_X, twistHom_apply, twist_inv_C ψ hconst hiter hs hst]
  ext n
  have h1 : ∀ i ≤ n, coeff i f = coeff i ((trunc (n + 1) f : Polynomial A) : PowerSeries A) :=
    fun i hi => (coeff_coe_trunc_of_lt (Nat.lt_succ_of_le hi)).symm
  rw [twist_congr _ (fun i hi => twist_congr _ (fun j hj => h1 j (hj.trans hi))), hpoly, ← h1 n le_rfl]
end

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A]

lemma hasBoundedCoeffs_twist (φ : A →+* PowerSeries A) (hφ : ∀ a l, ‖coeff l (φ a)‖ ≤ ‖a‖) {f : PowerSeries A}
    (hf : IsBounded f) : IsBounded (twist φ f) ∧ supNorm (twist φ f) ≤ supNorm f := by
  have h : ∀ n, ‖coeff n (twist φ f)‖ ≤ supNorm f := fun n => by
    rw [coeff_twist]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (supNorm_nonneg _)
      fun i _ => (hφ _ _).trans (le_supNorm hf i)
  exact ⟨hasBoundedCoeffs_of_bound h, supNorm_le (supNorm_nonneg _) h⟩

lemma psiSeries_le (ψ : A →+* PowerSeries A) (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) {s : A} (hs1 : ‖s‖ ≤ 1)
    (a : A) (l : ℕ) : ‖coeff l (seriesSubstitution ψ s a)‖ ≤ ‖a‖ := by
  rw [coeff_psiSeries, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs1)).trans (hle a l)
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield

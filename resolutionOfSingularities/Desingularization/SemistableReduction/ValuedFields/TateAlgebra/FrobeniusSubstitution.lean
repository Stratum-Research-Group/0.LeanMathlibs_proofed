import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoxEquivalence
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation
open MvPowerSeries

section
variable {σ : Type*} {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma coeff_mul_pow_char (N : ℕ) (F Q : MvPowerSeries σ R) (m : σ →₀ ℕ)
    (hm : ∀ i, m i < p ^ N) :
    coeff m (F * Q ^ p ^ N) = coeff m F * (constantCoeff Q) ^ p ^ N := by
  classical
  have : ExpChar R p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hQ : Q ^ p ^ N = MvPowerSeries.map (iterateFrobenius R p N)
      (MvPowerSeries.expand (p ^ N) (pow_ne_zero N hp0) Q) :=
    (MvPowerSeries.map_iterateFrobenius_expand p hp0 Q N).symm
  rw [coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      apply hne
      simp at hab
      simp [hab]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (Finsupp.ext h)
    have hbi : b i < p ^ N := lt_of_le_of_lt (by rw [← hab]; simp) (hm i)
    have hnd : ¬ p ^ N ∣ b i := fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd hbi)
    rw [hQ, MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_of_not_dvd _ _ _ hnd, map_zero,
      mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) h
end

section
variable {R : Type u} [CommRing R] {n n' : ℕ}

lemma coeff_subst_inl (f : MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ) :
    coeff (Finsupp.mapDomain Sum.inl K)
      (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') R)) f) = coeff K f := by
  classical
  have ha : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') R)) :=
    hasSubst_of_constantCoeff_zero (fun m => by simp)
  rw [coeff_subst ha]
  have key : ∀ d : Fin n →₀ ℕ,
      (d.prod fun s e => (X (Sum.inl s) : MvPowerSeries (Fin n ⊕ Fin n') R) ^ e)
        = monomial (Finsupp.mapDomain Sum.inl d) 1 := by
    intro d
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a b f ha hb ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih,
        Finsupp.prod_single_index (by simp), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        X_pow_eq, monomial_mul_monomial, one_mul, add_comm]
  simp_rw [key, coeff_monomial]
  rw [finsum_eq_single _ K]
  · simp
  · intro d hd
    rw [if_neg]
    · simp
    intro h
    exact hd (Finsupp.mapDomain_injective Sum.inl_injective h).symm
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

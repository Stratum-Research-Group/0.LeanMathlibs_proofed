import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Finset.HasAntidiagonal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

lemma charP_mvPowerSeries {σ : Type*} {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p :=
  have hi : Function.Injective (algebraMap R (MvPowerSeries σ R)) := by
    intro a b h
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
    simpa using MvPowerSeries.C_injective h
  charP_of_injective_algebraMap hi p

section
variable {j : ℕ} {P : Type u} [NormedField P]
  (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))

noncomputable def divisorFamily (K : Fin j →₀ ℕ) (f : series j P) : series j P := coeff K (T f)

noncomputable def divisor (i : Fin j) (n : ℕ) (f : series j P) : series j P := divisorFamily T (Finsupp.single i n) f

variable {T}

lemma hasseDeriv_add (K : Fin j →₀ ℕ) (f g : series j P) : divisorFamily T K (f + g) = divisorFamily T K f + divisorFamily T K g := by
  simp [divisorFamily]

lemma hasseDeriv_sub (K : Fin j →₀ ℕ) (f g : series j P) : divisorFamily T K (f - g) = divisorFamily T K f - divisorFamily T K g := by
  simp [divisorFamily]

lemma hasseDeriv_neg (K : Fin j →₀ ℕ) (f : series j P) : divisorFamily T K (-f) = -divisorFamily T K f := by
  simp [divisorFamily]

lemma hasseDeriv_zero (K : Fin j →₀ ℕ) : divisorFamily T K 0 = 0 := by simp [divisorFamily]

lemma hasseDeriv_smul (K : Fin j →₀ ℕ) (c : P) (f : series j P) : divisorFamily T K (c • f) = c • divisorFamily T K f := by
  simp only [divisorFamily, map_smul]
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def]

lemma hasseDeriv_sum {ι : Type*} (s : Finset ι) (K : Fin j →₀ ℕ) (f : ι → series j P) :
    divisorFamily T K (∑ x ∈ s, f x) = ∑ x ∈ s, divisorFamily T K (f x) := by
  simp [divisorFamily, map_sum]

lemma hasseDeriv_mul (K : Fin j →₀ ℕ) (f g : series j P) :
    divisorFamily T K (f * g) = ∑ x ∈ antidiagonal K, divisorFamily T x.1 f * divisorFamily T x.2 g := by
  simp [divisorFamily, map_mul, coeff_mul]

lemma hasseDeriv_algebraMap (K : Fin j →₀ ℕ) (c : P) :
    divisorFamily T K (algebraMap P (series j P) c) = if K = 0 then algebraMap P (series j P) c else 0 := by
  simp only [divisorFamily, AlgHom.commutes]
  rw [MvPowerSeries.algebraMap_apply, coeff_C]

lemma hasseDeriv_one (K : Fin j →₀ ℕ) : divisorFamily T K 1 = if K = 0 then 1 else 0 := by
  simpa using hasseDeriv_algebraMap (T := T) K 1

lemma hasseDeriv_zero_index (hT : ∀ f, constantCoeff (T f) = f) (f : series j P) : divisorFamily T 0 f = f := by
  simp [divisorFamily, hT]

lemma partialDeriv_add (i : Fin j) (n : ℕ) (f g : series j P) : divisor T i n (f + g) = divisor T i n f + divisor T i n g :=
  hasseDeriv_add _ f g

lemma partialDeriv_sub (i : Fin j) (n : ℕ) (f g : series j P) : divisor T i n (f - g) = divisor T i n f - divisor T i n g :=
  hasseDeriv_sub _ f g

lemma partialDeriv_smul (i : Fin j) (n : ℕ) (c : P) (f : series j P) : divisor T i n (c • f) = c • divisor T i n f :=
  hasseDeriv_smul _ c f

lemma partialDeriv_zero (i : Fin j) (n : ℕ) : divisor T i n 0 = 0 := hasseDeriv_zero _

lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin j) (n : ℕ) (f : ι → series j P) :
    divisor T i n (∑ x ∈ s, f x) = ∑ x ∈ s, divisor T i n (f x) := hasseDeriv_sum s _ f

lemma partialDeriv_mul (i : Fin j) (n : ℕ) (f g : series j P) :
    divisor T i n (f * g) = ∑ x ∈ antidiagonal n, divisor T i x.1 f * divisor T i x.2 g := by
  simp only [divisor, hasseDeriv_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

lemma partialDeriv_zero_index (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (f : series j P) : divisor T i 0 f = f := by
  simp [divisor, hasseDeriv_zero_index hT]

lemma partialDeriv_algebraMap (i : Fin j) (n : ℕ) (c : P) :
    divisor T i n (algebraMap P (series j P) c) = if n = 0 then algebraMap P (series j P) c else 0 := by
  simp [divisor, hasseDeriv_algebraMap]

lemma partialDeriv_one (i : Fin j) (n : ℕ) : divisor T i n 1 = if n = 0 then 1 else 0 := by
  simpa using partialDeriv_algebraMap (T := T) i n 1

lemma partialDeriv_C (i : Fin j) (n : ℕ) (c : P) : divisor T i n (C c) = if n = 0 then C c else 0 := by
  have := partialDeriv_algebraMap (T := T) i n c
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

lemma partialDeriv_generator {β : Fin j → series j P} (hT : IsBoundedTaylorSeries β T) (i m : Fin j) (n : ℕ) :
    divisor T i n (β m) = if n = 0 then β m else if n = 1 ∧ m = i then 1 else 0 := by
  simp only [divisor, divisorFamily, hT.2 m, map_add, coeff_C, coeff_X]
  by_cases hn : n = 0
  · subst hn
    have : ¬ (0 : Fin j →₀ ℕ) = Finsupp.single m 1 := by
      intro h; have := congrArg (fun F : Fin j →₀ ℕ => F m) h; simp at this
    simp [this]
  · have h1 : Finsupp.single i n ≠ 0 := by simpa using hn
    simp only [h1, if_false, zero_add, hn, Finsupp.single_eq_single_iff]
    by_cases h : n = 1 ∧ m = i
    · rw [if_pos (Or.inl ⟨h.2.symm, h.1⟩), if_pos h]
    · rw [if_neg, if_neg h]
      rintro (⟨h2, h3⟩ | ⟨h2, _⟩)
      · exact h ⟨h3, h2.symm⟩
      · exact h2

section
variable {p : ℕ} [Fact p.Prime] [CharP P p]

lemma partialDeriv_pow_pow (i : Fin j) (e n : ℕ) (f : series j P) :
    divisor T i (p ^ e * n) (f ^ p ^ e) = (divisor T i n f) ^ p ^ e := by
  haveI : CharP (series j P) p := charP_mvPowerSeries p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [divisor, divisorFamily, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map]
  have : Finsupp.single i (p ^ e * n) = (p ^ e) • Finsupp.single i n := by
    simp [Finsupp.smul_single]
  rw [this, coeff_expand_smul, iterateFrobenius_def]

lemma partialDeriv_pow_pow_of_ne (i : Fin j) (e m : ℕ) (f : series j P) (h : ¬ p ^ e ∣ m) :
    divisor T i m (f ^ p ^ e) = 0 := by
  haveI : CharP (series j P) p := charP_mvPowerSeries p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [divisor, divisorFamily, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map,
    coeff_expand_of_not_dvd _ _ _ (i := i) (by simpa using h), map_zero]

end
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

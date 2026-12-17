import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Finset.HasAntidiagonal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

lemma mvPowerSeries_charP {σ : Type*} {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p :=
  have hi : Function.Injective (algebraMap R (MvPowerSeries σ R)) := by
    intro a b h
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
    simpa using MvPowerSeries.C_injective h
  charP_of_injective_algebraMap hi p

section
variable {j : ℕ} {P : Type u} [NormedField P]
  (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

noncomputable def hasseDeriv (K : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := coeff K (T f)

noncomputable def hasseDerivAlong (i : Fin j) (n : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := hasseDeriv T (Finsupp.single i n) f

variable {T}

lemma hasseDeriv_add (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (f + g) = hasseDeriv T K f + hasseDeriv T K g := by
  simp [hasseDeriv]

lemma hasseDeriv_sub (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (f - g) = hasseDeriv T K f - hasseDeriv T K g := by
  simp [hasseDeriv]

lemma hasseDeriv_neg (K : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (-f) = -hasseDeriv T K f := by
  simp [hasseDeriv]

lemma hasseDeriv_map_zero (K : Fin j →₀ ℕ) : hasseDeriv T K 0 = 0 := by simp [hasseDeriv]

lemma hasseDeriv_smul (K : Fin j →₀ ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (c • f) = c • hasseDeriv T K f := by
  simp only [hasseDeriv, map_smul]
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def]

lemma hasseDeriv_sum {ι : Type*} (s : Finset ι) (K : Fin j →₀ ℕ) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv T K (∑ x ∈ s, f x) = ∑ x ∈ s, hasseDeriv T K (f x) := by
  simp [hasseDeriv, map_sum]

lemma hasseDeriv_mul (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv T K (f * g) = ∑ x ∈ antidiagonal K, hasseDeriv T x.1 f * hasseDeriv T x.2 g := by
  simp [hasseDeriv, map_mul, coeff_mul]

lemma hasseDeriv_algebraMap (K : Fin j →₀ ℕ) (c : P) :
    hasseDeriv T K (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = if K = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  simp only [hasseDeriv, AlgHom.commutes]
  rw [MvPowerSeries.algebraMap_apply, coeff_C]

lemma hasseDeriv_one (K : Fin j →₀ ℕ) : hasseDeriv T K 1 = if K = 0 then 1 else 0 := by
  simpa using hasseDeriv_algebraMap (T := T) K 1

lemma hasseDeriv_zero (hT : ∀ f, constantCoeff (T f) = f) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T 0 f = f := by
  simp [hasseDeriv, hT]

lemma hasseDerivAlong_add (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (f + g) = hasseDerivAlong T i n f + hasseDerivAlong T i n g :=
  hasseDeriv_add _ f g

lemma hasseDerivAlong_sub (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (f - g) = hasseDerivAlong T i n f - hasseDerivAlong T i n g :=
  hasseDeriv_sub _ f g

lemma hasseDerivAlong_smul (i : Fin j) (n : ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (c • f) = c • hasseDerivAlong T i n f :=
  hasseDeriv_smul _ c f

lemma hasseDerivAlong_map_zero (i : Fin j) (n : ℕ) : hasseDerivAlong T i n 0 = 0 := hasseDeriv_map_zero _

lemma hasseDerivAlong_sum {ι : Type*} (s : Finset ι) (i : Fin j) (n : ℕ) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i n (∑ x ∈ s, f x) = ∑ x ∈ s, hasseDerivAlong T i n (f x) := hasseDeriv_sum s _ f

lemma hasseDerivAlong_mul (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i n (f * g) = ∑ x ∈ antidiagonal n, hasseDerivAlong T i x.1 f * hasseDerivAlong T i x.2 g := by
  simp only [hasseDerivAlong, hasseDeriv_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

lemma hasseDerivAlong_zero (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i 0 f = f := by
  simp [hasseDerivAlong, hasseDeriv_zero hT]

lemma hasseDerivAlong_algebraMap (i : Fin j) (n : ℕ) (c : P) :
    hasseDerivAlong T i n (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = if n = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  simp [hasseDerivAlong, hasseDeriv_algebraMap]

lemma hasseDerivAlong_one (i : Fin j) (n : ℕ) : hasseDerivAlong T i n 1 = if n = 0 then 1 else 0 := by
  simpa using hasseDerivAlong_algebraMap (T := T) i n 1

lemma hasseDerivAlong_C (i : Fin j) (n : ℕ) (c : P) : hasseDerivAlong T i n (C c) = if n = 0 then C c else 0 := by
  have := hasseDerivAlong_algebraMap (T := T) i n c
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

lemma hasseDerivAlong_coord {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i m : Fin j) (n : ℕ) :
    hasseDerivAlong T i n (β m) = if n = 0 then β m else if n = 1 ∧ m = i then 1 else 0 := by
  simp only [hasseDerivAlong, hasseDeriv, hT.2 m, map_add, coeff_C, coeff_X]
  by_cases hn : n = 0
  · subst hn
    have : ¬ (0 : Fin j →₀ ℕ) = Finsupp.single m 1 := by
      intro h
      have := congrArg (fun F : Fin j →₀ ℕ => F m) h
      simp at this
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

lemma hasseDerivAlong_pow_char_pow (i : Fin j) (e n : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i (p ^ e * n) (f ^ p ^ e) = (hasseDerivAlong T i n f) ^ p ^ e := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := mvPowerSeries_charP p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [hasseDerivAlong, hasseDeriv, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map]
  have : Finsupp.single i (p ^ e * n) = (p ^ e) • Finsupp.single i n := by
    simp [Finsupp.smul_single]
  rw [this, coeff_expand_smul, iterateFrobenius_def]

lemma hasseDerivAlong_pow_char_pow_of_not_dvd (i : Fin j) (e m : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ¬ p ^ e ∣ m) :
    hasseDerivAlong T i m (f ^ p ^ e) = 0 := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := mvPowerSeries_charP p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [hasseDerivAlong, hasseDeriv, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map,
    coeff_expand_of_not_dvd _ _ _ (i := i) (by simpa using h), map_zero]

end
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

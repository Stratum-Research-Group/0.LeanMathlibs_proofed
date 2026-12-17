import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MonomialQuotient
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm IsOrthogonalBasis)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open PowerSeries

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A]

lemma principalCoeff_eq (f : PowerSeries A) (I : Unit →₀ ℕ) : MvPowerSeries.coeff I f = coeff (I ()) f := by
  rw [coeff_def rfl]

lemma le_supNorm {f : PowerSeries A} (hf : IsBounded f) (n : ℕ) : ‖coeff n f‖ ≤ supNorm f := by
  have := norm_coeff_le_supNorm hf (Finsupp.single () n)
  rw [principalCoeff_eq] at this
  simpa using this

lemma supNorm_le {f : PowerSeries A} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖coeff n f‖ ≤ C) : supNorm f ≤ C :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_le hC fun I => by rw [principalCoeff_eq]; exact h _

lemma hasBoundedCoeffs_of_bound {f : PowerSeries A} {C : ℝ} (h : ∀ n, ‖coeff n f‖ ≤ C) : IsBounded f :=
  ⟨C, fun I => by rw [principalCoeff_eq]; exact h _⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p]

lemma coeff_pow_char (f : PowerSeries A) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f ^ p else 0 := by
  have h1 : n < n + 1 := Nat.lt_succ_self n
  rw [← coeff_coe_trunc_of_lt h1, ← trunc_trunc_pow, coeff_coe_trunc_of_lt h1, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand p, Polynomial.coeff_map,
    Polynomial.coeff_expand hp.out.pos]
  split_ifs with h
  · rw [frobenius_def, coeff_trunc, if_pos]
    exact lt_of_le_of_lt (Nat.div_le_self n p) h1
  · rw [frobenius_def, zero_pow hp.out.ne_zero]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def monomialAlgebraMap (z : σ → A) (I : σ → Fin p) : A := ∏ i, z i ^ (I i : ℕ)

noncomputable def monomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : PowerSeries A :=
  C (monomialAlgebraMap z fun i => I (Sum.inl i)) * X ^ (I (Sum.inr 0) : ℕ)

def gluingMap (I₁ : σ → Fin p) (e : Fin p) : σ ⊕ Fin 1 → Fin p := Sum.elim I₁ fun _ => e

lemma piecewise_eq (I : σ ⊕ Fin 1 → Fin p) : gluingMap (fun i => I (Sum.inl i)) (I (Sum.inr 0)) = I := by
  funext m; rcases m with i | a
  · rfl
  · simp [gluingMap, Fin.fin_one_eq_zero a]

lemma sum_piecewise {M : Type*} [AddCommMonoid M] (g : (σ ⊕ Fin 1 → Fin p) → M) :
    ∑ I, g I = ∑ I₁ : σ → Fin p, ∑ e : Fin p, g (gluingMap I₁ e) := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow σ (Fin 1) (Fin p) |>.trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin p)))) _ _
    fun I => (congrArg g (piecewise_eq I)).symm

lemma not_dvd_sub {n e : ℕ} (he : e < p) (hen : e ≤ n) (hne : e ≠ n % p) : ¬ p ∣ n - e := by
  rintro ⟨k, hk⟩
  apply hne
  have : n = e + p * k := by omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

lemma coeff_span (z : σ → A) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A) (n : ℕ) :
    coeff n (∑ I, monomialSeries z I * c I ^ p) = ∑ I₁ : σ → Fin p,
      monomialAlgebraMap z I₁ * coeff (n / p) (c (gluingMap I₁ ⟨n % p, Nat.mod_lt _ hp.out.pos⟩)) ^ p := by
  rw [map_sum, sum_piecewise]
  refine Finset.sum_congr rfl fun I₁ _ => ?_
  rw [Finset.sum_eq_single (⟨n % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)]
  · simp only [monomialSeries, gluingMap, Sum.elim_inl, Sum.elim_inr]
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.mod_le n p), coeff_pow_char, if_pos]
    · have h2 : n - n % p = p * (n / p) := by have := Nat.div_add_mod n p; omega
      rw [h2, Nat.mul_div_cancel_left _ hp.out.pos]
    · exact ⟨n / p, by have := Nat.div_add_mod n p; omega⟩
  · intro e _ hne
    simp only [monomialSeries, gluingMap, Sum.elim_inl, Sum.elim_inr]
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_pow_char, if_neg (not_dvd_sub e.2 hle (fun h => hne (Fin.ext h))), mul_zero]
    · rw [mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
  {σ : Type} [Fintype σ] [DecidableEq σ]

lemma hasBoundedCoeffs_mvPowerSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : IsBounded (monomialSeries z I) :=
  hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) _)

lemma hasBoundedCoeffs_sum_span (z : σ → A) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A) (hc : ∀ I, IsBounded (c I)) :
    IsBounded (∑ I, monomialSeries z I * c I ^ p) :=
  hasBoundedCoeffs_sum _ _ fun I _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_mvPowerSeries z I) (hasBoundedCoeffs_pow (hc I) p)

theorem series_orthogonal (z : σ → A) (hz : IsOrthogonalBasis p z) (c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A)
    (hc : ∀ I, IsBounded (c I)) (J : σ ⊕ Fin 1 → Fin p) :
    supNorm (c J) ^ p ≤ supNorm (∑ I, monomialSeries z I * c I ^ p) := by
  have hT := hasBoundedCoeffs_sum_span z c hc
  rw [← supNorm_pow (hc J)]
  apply supNorm_le (supNorm_nonneg _)
  intro n
  rw [coeff_pow_char]
  split_ifs with hd
  · set N' := p * (n / p) + (J (Sum.inr 0) : ℕ) with hN'
    have hN1 : N' / p = n / p := by
      rw [hN', Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (J (Sum.inr 0)).2, add_zero]
    have hN2 : N' % p = J (Sum.inr 0) := by
      rw [hN', Nat.mul_add_mod, Nat.mod_eq_of_lt (J (Sum.inr 0)).2]
    have h1 := le_supNorm hT N'
    rw [coeff_span] at h1
    have h2 := (hz.2 (fun I₁ => coeff (N' / p) (c (gluingMap I₁ ⟨N' % p, Nat.mod_lt _ hp.out.pos⟩)))
      (fun i => J (Sum.inl i))).1
    have hfin : (⟨N' % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) = J (Sum.inr 0) := Fin.ext hN2
    simp only [monomialAlgebraMap] at h1
    rw [hfin, piecewise_eq, hN1] at h2
    rw [norm_pow]
    refine h2.trans ?_
    rw [hfin] at h1
    simpa [hN1] using h1
  · simp [supNorm_nonneg]

theorem series_mem_span (z : σ → A) (hz : IsOrthogonalBasis p z) (h : PowerSeries A) (hh : IsBounded h) :
    ∃ c : (σ ⊕ Fin 1 → Fin p) → PowerSeries A, (∀ I, IsBounded (c I)) ∧ h = ∑ I, monomialSeries z I * c I ^ p := by
  choose a ha using fun n => hz.1 (coeff n h)
  have hb : ∀ n I, ‖a n I‖ ≤ max 1 (supNorm h) := by
    intro n I
    by_cases h1 : ‖a n I‖ ≤ 1
    · exact le_max_of_le_left h1
    push_neg at h1
    have h2 := (hz.2 (a n) I).1
    rw [← ha n] at h2
    exact le_max_of_le_right ((le_self_pow₀ h1.le hp.out.ne_zero).trans (h2.trans (le_supNorm hh n)))
  refine ⟨fun I => PowerSeries.mk fun m => a (p * m + (I (Sum.inr 0) : ℕ)) (fun i => I (Sum.inl i)),
    fun I => hasBoundedCoeffs_of_bound fun m => by rw [coeff_mk]; exact hb _ _, ?_⟩
  ext n
  rw [coeff_span, ha n]
  refine Finset.sum_congr rfl fun I₁ _ => ?_
  simp only [coeff_mk, gluingMap, Sum.elim_inl, Sum.elim_inr, monomialAlgebraMap, Nat.div_add_mod]
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield

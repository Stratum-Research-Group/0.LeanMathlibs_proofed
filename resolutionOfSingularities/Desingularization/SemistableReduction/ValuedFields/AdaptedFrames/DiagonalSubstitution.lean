import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SumVariableSplitting
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma prod_monomial_eq {τ ι : Type} (s : Finset ι) (m : ι → (τ →₀ ℕ)) (c : ι → R) :
    ∏ i ∈ s, (monomial (m i) (c i) : MvPowerSeries τ R) = monomial (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

lemma pow_diagonal (s : σ) (n : ℕ) :
    (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        monomial (Finsupp.single (Sum.inl s) k + Finsupp.single (Sum.inr s) (n - k)) (n.choose k : R) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, ← map_natCast (C (σ := σ ⊕ σ) (R := R)),
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]

noncomputable def monomialExponent (d : σ →₀ ℕ) (k : σ → ℕ) : σ ⊕ σ →₀ ℕ :=
  ∑ s, (Finsupp.single (Sum.inl s) (k s) + Finsupp.single (Sum.inr s) (d s - k s))

lemma monomialExponent_inl (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : monomialExponent d k (Sum.inl t) = k t := by
  simp [monomialExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma monomialExponent_inr (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : monomialExponent d k (Sum.inr t) = d t - k t := by
  simp [monomialExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma prod_X_mul_X (d : σ →₀ ℕ) :
    (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      ∑ k ∈ Fintype.piFinset (fun s => Finset.range (d s + 1)),
        monomial (monomialExponent d k) (∏ s, ((d s).choose (k s) : R)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [pow_diagonal]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_monomial_eq]
  rfl

lemma coeff_prod_diagonal (d : σ →₀ ℕ) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      if d = leftPart e + rightPart e then ∏ s, ((d s).choose (leftPart e s) : R) else 0 := by
  rw [prod_X_mul_X, map_sum]
  simp_rw [coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fun s => leftPart e s)]
    · rw [if_pos]
      ext (t | t)
      · simp [monomialExponent_inl]
      · simp [monomialExponent_inr, hd]
    · intro k _ hne
      rw [if_neg]
      intro h
      apply hne
      funext t
      have := congrArg (· (Sum.inl t)) h
      simp only [monomialExponent_inl] at this
      simp [this]
    · intro hnot
      exfalso
      apply hnot
      simp only [Fintype.mem_piFinset, Finset.mem_range, hd]
      intro s; simp
  · refine Finset.sum_eq_zero fun k hk => if_neg ?_
    intro h
    apply hd
    ext t
    have h1 := congrArg (· (Sum.inl t)) h
    have h2 := congrArg (· (Sum.inr t)) h
    simp only [monomialExponent_inl, monomialExponent_inr] at h1 h2
    rw [Fintype.mem_piFinset] at hk
    have := hk t
    simp only [Finset.mem_range] at this
    simp only [Finsupp.coe_add, Pi.add_apply, leftPart_apply, rightPart_apply]
    omega

lemma hasSubst_diagonal :
    HasSubst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) :=
  hasSubst_of_constantCoeff_zero (fun s => by simp)

lemma coeff_subst_diagonal (f : MvPowerSeries σ R) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (subst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) f) =
      (∏ s, ((leftPart e s + rightPart e s).choose (leftPart e s) : R)) * coeff (leftPart e + rightPart e) f := by
  rw [coeff_subst hasSubst_diagonal, finsum_eq_single _ (leftPart e + rightPart e)]
  · rw [coeff_prod_diagonal, if_pos rfl, smul_eq_mul, mul_comm]
    simp
  · intro d hd
    rw [coeff_prod_diagonal, if_neg hd, smul_zero]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction

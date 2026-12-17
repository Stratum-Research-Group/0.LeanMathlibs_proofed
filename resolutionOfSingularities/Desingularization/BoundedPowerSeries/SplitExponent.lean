import Desingularization.BoundedPowerSeries.UncurryPowerSeries

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma prod_monomial {τ ι : Type} (s : Finset ι) (m : ι → (τ →₀ ℕ)) (c : ι → R) :
    ∏ i ∈ s, (monomial (m i) (c i) : MvPowerSeries τ R) = monomial (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

lemma X_inl_add_X_inr_pow (s : σ) (n : ℕ) :
    (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        monomial (Finsupp.single (Sum.inl s) k + Finsupp.single (Sum.inr s) (n - k)) (n.choose k : R) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, ← map_natCast (C (σ := σ ⊕ σ) (R := R)),
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]

noncomputable def splitExponent (d : σ →₀ ℕ) (k : σ → ℕ) : σ ⊕ σ →₀ ℕ :=
  ∑ s, (Finsupp.single (Sum.inl s) (k s) + Finsupp.single (Sum.inr s) (d s - k s))

lemma splitExponent_inl (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : splitExponent d k (Sum.inl t) = k t := by
  simp [splitExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma splitExponent_inr (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : splitExponent d k (Sum.inr t) = d t - k t := by
  simp [splitExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma finsuppProd_X_inl_add_X_inr_pow (d : σ →₀ ℕ) :
    (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      ∑ k ∈ Fintype.piFinset (fun s => Finset.range (d s + 1)),
        monomial (splitExponent d k) (∏ s, ((d s).choose (k s) : R)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [X_inl_add_X_inr_pow]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_monomial]
  rfl

lemma coeff_prod_X_inl_add_X_inr_pow (d : σ →₀ ℕ) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      if d = inlPart e + inrPart e then ∏ s, ((d s).choose (inlPart e s) : R) else 0 := by
  rw [finsuppProd_X_inl_add_X_inr_pow, map_sum]
  simp_rw [coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fun s => inlPart e s)]
    · rw [if_pos]
      ext (t | t)
      · simp [splitExponent_inl]
      · simp [splitExponent_inr, hd]
    · intro k _ hne
      rw [if_neg]
      intro h
      apply hne
      funext t
      have := congrArg (· (Sum.inl t)) h
      simp only [splitExponent_inl] at this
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
    simp only [splitExponent_inl, splitExponent_inr] at h1 h2
    rw [Fintype.mem_piFinset] at hk
    have := hk t
    simp only [Finset.mem_range] at this
    simp only [Finsupp.coe_add, Pi.add_apply, inlPart_apply, inrPart_apply]
    omega

lemma hasSubst_X_inl_add_X_inr :
    HasSubst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) :=
  hasSubst_of_constantCoeff_zero (fun s => by simp)

lemma coeff_subst_X_inl_add_X_inr (f : MvPowerSeries σ R) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (subst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) f) =
      (∏ s, ((inlPart e s + inrPart e s).choose (inlPart e s) : R)) * coeff (inlPart e + inrPart e) f := by
  rw [coeff_subst hasSubst_X_inl_add_X_inr, finsum_eq_single _ (inlPart e + inrPart e)]
  · rw [coeff_prod_X_inl_add_X_inr_pow, if_pos rfl, smul_eq_mul, mul_comm]
    simp
  · intro d hd
    rw [coeff_prod_X_inl_add_X_inr_pow, if_neg hd, smul_zero]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

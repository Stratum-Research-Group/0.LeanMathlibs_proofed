import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorExpansionUniqueness
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [CommRing P]

lemma prod_monomial {τ ι : Type*} (s : Finset ι) (e : ι → τ →₀ ℕ) (c : ι → P) :
    ∏ i ∈ s, (monomial (e i) (c i) : MvPowerSeries τ P) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C_apply]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      monomial_mul_monomial]

lemma sumElim_inj {a b c d : Fin j →₀ ℕ} :
    Finsupp.sumElim a b = Finsupp.sumElim c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · ext x
      have := congrArg (fun M => M (Sum.inl x)) h
      simpa using this
    · ext x
      have := congrArg (fun M => M (Sum.inr x)) h
      simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

lemma X_inl_pow_mul_X_inr_pow_mul_natCast (s : Fin j) (a b c : ℕ) :
    (X (Sum.inl s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ a * X (Sum.inr s) ^ b * (c : MvPowerSeries _ P) =
      monomial (Finsupp.single (Sum.inl s) a + Finsupp.single (Sum.inr s) b) (c : P) := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← map_natCast (C : P →+* MvPowerSeries _ P),
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul, one_mul]

lemma coeff_sumElim_prod_X_add_X_pow (d I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K)
        (∏ s, (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ (d s)) =
      if d = I + K then ∏ s, (((I s + K s).choose (K s) : ℕ) : P) else 0 := by
  classical
  simp_rw [add_pow]
  rw [Finset.prod_univ_sum]
  have hF : ∀ κ : Fin j → ℕ, ∏ s, (X (Sum.inl s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ (κ s) *
      X (Sum.inr s) ^ (d s - κ s) * (((d s).choose (κ s) : ℕ) : MvPowerSeries _ P) =
      monomial (Finsupp.sumElim (Finsupp.equivFunOnFinite.symm κ)
        (d - Finsupp.equivFunOnFinite.symm κ)) (∏ s, (((d s).choose (κ s) : ℕ) : P)) := by
    intro κ
    simp_rw [X_inl_pow_mul_X_inr_pow_mul_natCast]
    rw [prod_monomial]
    have hA : (∑ s, (Finsupp.single (Sum.inl s) (κ s) + Finsupp.single (Sum.inr s) (d s - κ s))) =
        Finsupp.sumElim (Finsupp.equivFunOnFinite.symm κ) (d - Finsupp.equivFunOnFinite.symm κ) := by
      ext (x | x)
      · simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
      · simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Sum.inl.injEq, reduceCtorEq, if_false, zero_add, Sum.inr.injEq, Finsupp.sumElim_inr,
          Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
    rw [hA]
  rw [Finset.sum_congr rfl (fun κ _ => hF κ), map_sum]
  simp_rw [coeff_monomial, sumElim_inj]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fun s => I s)]
    · rw [if_pos]
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [hd, Finsupp.add_apply, Nat.choose_symm_add]
      · constructor
        · ext x
          simp
        · ext x
          simp [hd]
    · intro κ _ hκ
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hκ
      funext s
      have := congrArg (fun M => M s) h1
      simpa using this.symm
    · intro hI
      exfalso
      apply hI
      rw [Fintype.mem_piFinset]
      intro s
      rw [Finset.mem_range, hd, Finsupp.add_apply]
      omega
  · refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hd
    rw [Fintype.mem_piFinset] at hκ
    ext s
    have e1 := congrArg (fun M => M s) h1
    have e2 := congrArg (fun M => M s) h2
    have e3 := hκ s
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_tsub, Pi.sub_apply] at e1 e2
    rw [Finset.mem_range] at e3
    rw [Finsupp.add_apply]
    omega

lemma hasSubst_X_inl_add_X_inr : HasSubst (fun i : Fin j =>
    (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin j ⊕ Fin j) P)) :=
  hasSubst_of_constantCoeff_zero fun i => by simp

noncomputable def translateAlgHom : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j ⊕ Fin j) P :=
  substAlgHom hasSubst_X_inl_add_X_inr

lemma coeff_sumElim_translateAlgHom (f : MvPowerSeries (Fin j) P) (I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K) (translateAlgHom f) =
      (∏ s, (((I s + K s).choose (K s) : ℕ) : P)) * coeff (I + K) f := by
  classical
  rw [translateAlgHom, coe_substAlgHom, coeff_subst hasSubst_X_inl_add_X_inr]
  have : ∀ d : Fin j →₀ ℕ, coeff d f • coeff (Finsupp.sumElim I K) (d.prod fun s e =>
      (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin j ⊕ Fin j) P) ^ e) =
      if d = I + K then coeff (I + K) f * ∏ s, (((I s + K s).choose (K s) : ℕ) : P) else 0 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), coeff_sumElim_prod_X_add_X_pow, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [finsum_congr this, finsum_eq_single _ (I + K) (fun d hd => if_neg hd), if_pos rfl, mul_comm]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

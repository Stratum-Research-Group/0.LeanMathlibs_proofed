import Foliation.CodimOne.Local.DerivationExponentialFlow

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Foliation.CodimOne.Local

noncomputable section

open MvPowerSeries

section PsiC

variable {V κ : Type*} [Field κ] [DecidableEq V]

def coeffSubst (σ : κ →+* MvPowerSeries V κ) (f : MvPowerSeries V κ) : MvPowerSeries V κ :=
  fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 (σ (coeff x.1 f))

theorem coeff_coeffSubst (σ : κ →+* MvPowerSeries V κ) (f : MvPowerSeries V κ) (n : V →₀ ℕ) :
    coeff n (coeffSubst σ f) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 (σ (coeff x.1 f)) := rfl

theorem coeffSubst_add (σ : κ →+* MvPowerSeries V κ) (f g : MvPowerSeries V κ) :
    coeffSubst σ (f + g) = coeffSubst σ f + coeffSubst σ g := by
  ext n
  rw [map_add, coeff_coeffSubst, coeff_coeffSubst, coeff_coeffSubst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_add, map_add, map_add]

theorem coeffSubst_zero (σ : κ →+* MvPowerSeries V κ) : coeffSubst σ 0 = 0 := by
  ext n; rw [coeff_coeffSubst]; simp

theorem coeff_coeffSubst_congr (σ : κ →+* MvPowerSeries V κ) {f f' : MvPowerSeries V κ} {n : V →₀ ℕ}
    (h : ∀ m ≤ n, coeff m f = coeff m f') : ∀ m ≤ n, coeff m (coeffSubst σ f) = coeff m (coeffSubst σ f') := by
  intro m hm
  rw [coeff_coeffSubst, coeff_coeffSubst]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [h x.1 (le_trans (by rw [← hx]; exact le_self_add) hm)]

theorem mvPowerSeries_coeff_mul_congr_of_le {f f' g g' : MvPowerSeries V κ} {n : V →₀ ℕ} (hf : ∀ m ≤ n, coeff m f = coeff m f')
    (hg : ∀ m ≤ n, coeff m g = coeff m g') : coeff n (f * g) = coeff n (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hf x.1 (by rw [← hx]; exact le_self_add), hg x.2 (by rw [← hx]; exact le_add_self)]

theorem coeffSubst_coe_mvPolynomial (σ : κ →+* MvPowerSeries V κ) (P : MvPolynomial V κ) :
    coeffSubst σ (P : MvPowerSeries V κ) = MvPolynomial.eval₂ σ (fun v => X v) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    ext n
    rw [coeff_coeffSubst, MvPolynomial.eval₂_monomial]
    have hm : (m.prod fun v e => (X v : MvPowerSeries V κ) ^ e) = monomial m 1 := by
      exact (MvPowerSeries.monomial_one_eq m).symm
    rw [hm, coeff_mul_monomial, _root_.mul_one]
    by_cases hmn : m ≤ n
    · rw [if_pos hmn, Finset.sum_eq_single (m, n - m)]
      · rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have : x.1 ≠ m := by
          intro h1; apply hne
          ext1
          · exact h1
          · show x.2 = n - m
            rw [← hx, h1, add_tsub_cancel_left]
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_neg (Ne.symm this), map_zero, map_zero]
      · intro h; exfalso; apply h
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact add_tsub_cancel_of_le hmn
    · rw [if_neg hmn]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have : x.1 ≠ m := by
        intro h1; apply hmn; rw [← h1, ← hx]; exact le_self_add
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_neg (Ne.symm this), map_zero, map_zero]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, coeffSubst_add, hp, hq, MvPolynomial.eval₂_add]

theorem coeffSubst_mul (σ : κ →+* MvPowerSeries V κ) (f g : MvPowerSeries V κ) :
    coeffSubst σ (f * g) = coeffSubst σ f * coeffSubst σ g := by
  classical
  ext n
  set F := trunc' κ n f
  set G := trunc' κ n g
  have hF : ∀ m ≤ n, coeff m ((F : MvPolynomial V κ) : MvPowerSeries V κ) = coeff m f := fun m hm => by
    rw [MvPolynomial.coeff_coe, coeff_trunc', if_pos hm]
  have hG : ∀ m ≤ n, coeff m ((G : MvPolynomial V κ) : MvPowerSeries V κ) = coeff m g := fun m hm => by
    rw [MvPolynomial.coeff_coe, coeff_trunc', if_pos hm]
  have h1 : coeff n (coeffSubst σ (f * g)) = coeff n (coeffSubst σ (((F * G : MvPolynomial V κ)) : MvPowerSeries V κ)) := by
    refine coeff_coeffSubst_congr σ (fun m hm => ?_) n le_rfl
    rw [MvPolynomial.coe_mul]
    exact mvPowerSeries_coeff_mul_congr_of_le (fun m' hm' => (hF m' (le_trans hm' hm)).symm)
      (fun m' hm' => (hG m' (le_trans hm' hm)).symm)
  rw [h1, coeffSubst_coe_mvPolynomial, MvPolynomial.eval₂_mul, ← coeffSubst_coe_mvPolynomial, ← coeffSubst_coe_mvPolynomial]
  exact mvPowerSeries_coeff_mul_congr_of_le (coeff_coeffSubst_congr σ hF) (coeff_coeffSubst_congr σ hG)

theorem coeffSubst_one (σ : κ →+* MvPowerSeries V κ) : coeffSubst σ 1 = 1 := by
  have := coeffSubst_coe_mvPolynomial σ 1
  rw [MvPolynomial.coe_one, MvPolynomial.eval₂_one] at this
  exact this

def coeffSubstHom (σ : κ →+* MvPowerSeries V κ) : MvPowerSeries V κ →+* MvPowerSeries V κ where
  toFun := coeffSubst σ
  map_one' := coeffSubst_one σ
  map_mul' := coeffSubst_mul σ
  map_zero' := coeffSubst_zero σ
  map_add' := coeffSubst_add σ

theorem coeffSubstHom_apply (σ : κ →+* MvPowerSeries V κ) (f : MvPowerSeries V κ) : coeffSubstHom σ f = coeffSubst σ f := rfl

theorem coeffSubstHom_C (σ : κ →+* MvPowerSeries V κ) (c : κ) : coeffSubstHom σ (C c) = σ c := by
  rw [coeffSubstHom_apply, ← MvPolynomial.coe_C, coeffSubst_coe_mvPolynomial, MvPolynomial.eval₂_C]

theorem coeffSubstHom_X (σ : κ →+* MvPowerSeries V κ) (v : V) : coeffSubstHom σ (X v) = X v := by
  rw [coeffSubstHom_apply]
  conv_lhs => rw [← MvPolynomial.coe_X]
  rw [coeffSubst_coe_mvPolynomial, MvPolynomial.eval₂_X]

theorem coeffSubstHom_coe_mvPolynomial (σ : κ →+* MvPowerSeries V κ) (P : MvPolynomial V κ) :
    coeffSubstHom σ (P : MvPowerSeries V κ) = MvPolynomial.eval₂ σ (fun v => X v) P := coeffSubst_coe_mvPolynomial σ P

theorem coeffSubst_ne_zero (σ : κ →+* MvPowerSeries V κ) (hσ : ∀ c, constantCoeff (σ c) = c)
    {d : MvPowerSeries V κ} (hd : d ≠ 0) : coeffSubst σ d ≠ 0 := by
  classical
  have hS : {n : V →₀ ℕ | coeff n d ≠ 0}.Nonempty := by
    by_contra h
    apply hd; ext n
    by_contra hn
    exact h ⟨n, hn⟩
  obtain ⟨n, hn, hmin⟩ := wellFounded_lt.has_min _ hS
  intro h0
  have : coeff n (coeffSubst σ d) = coeff n d := by
    rw [coeff_coeffSubst, Finset.sum_eq_single (n, 0)]
    · rw [coeff_zero_eq_constantCoeff_apply, hσ]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h2 : x.2 ≠ 0 := by
        intro h2; apply hne; ext1
        · show x.1 = n; rw [← hx, h2, add_zero]
        · exact h2
      have hlt : x.1 < n := by
        refine lt_of_le_of_ne (by rw [← hx]; exact le_self_add) ?_
        intro h1; apply h2
        have : x.1 + x.2 = x.1 + 0 := by rw [hx, h1, add_zero]
        exact add_left_cancel this
      have : coeff x.1 d = 0 := by
        by_contra hc
        exact hmin x.1 hc hlt
      rw [this, map_zero, map_zero]
    · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
  rw [h0, map_zero] at this
  exact hn this.symm

theorem coeffSubstHom_injective (σ : κ →+* MvPowerSeries V κ) (hσ : ∀ c, constantCoeff (σ c) = c) :
    Function.Injective (coeffSubstHom σ) := by
  intro f g h
  by_contra hne
  apply coeffSubst_ne_zero σ hσ (sub_ne_zero.2 hne)
  rw [← coeffSubstHom_apply, map_sub, h, sub_self]

theorem coeffSubstHom_surjective (σ : κ →+* MvPowerSeries V κ) (hσ : ∀ c, constantCoeff (σ c) = c) :
    Function.Surjective (coeffSubstHom σ) := by
  classical
  intro g
  have hlt : ∀ (n : V →₀ ℕ) (x : (V →₀ ℕ) × (V →₀ ℕ)), x ∈ Finset.HasAntidiagonal.antidiagonal n → x.2 ≠ 0 → x.1 < n := by
    intro n x hx h2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine lt_of_le_of_ne (by rw [← hx]; exact le_self_add) ?_
    intro h1; apply h2
    have : x.1 + x.2 = x.1 + 0 := by rw [hx, h1, add_zero]
    exact add_left_cancel this
  let a : (V →₀ ℕ) → κ := wellFounded_lt.fix (fun n rec => coeff n g -
    ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
      if h : x.1.2 = 0 then 0 else coeff x.1.2 (σ (rec x.1.1 (hlt n x.1 x.2 h))))
  have ha : ∀ n, a n = coeff n g - ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      if x.2 = 0 then 0 else coeff x.2 (σ (a x.1)) := by
    intro n
    show WellFounded.fix _ _ n = _
    rw [WellFounded.fix_eq]
    congr 1
    rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x.1.2 = 0
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  refine ⟨(show MvPowerSeries V κ from fun n => a n), ?_⟩
  ext n
  rw [coeffSubstHom_apply, coeff_coeffSubst]
  have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 (σ (a x.1)) =
      coeff 0 (σ (a n)) + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, if x.2 = 0 then 0 else coeff x.2 (σ (a x.1)) := by
    rw [← Finset.add_sum_erase _ _ (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero])]
    rw [← Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal n) (fun x => if x.2 = 0 then 0 else coeff x.2 (σ (a x.1)))
      (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero])]
    rw [if_pos (show ((n, (0 : V →₀ ℕ)).2 = 0) from rfl), zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have h2 : x.2 ≠ 0 := by
      intro h2
      rw [Finset.mem_erase] at hx
      apply hx.1
      have hx2 := hx.2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx2
      ext1
      · show x.1 = n; rw [← hx2, h2, add_zero]
      · exact h2
    rw [if_neg h2]
  show ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 (σ (a x.1)) = coeff n g
  rw [hsplit, coeff_zero_eq_constantCoeff_apply, hσ, ha n]
  ring

theorem coeffSubstHom_mem_varsIdeal_pow [Fintype V] (σ : κ →+* MvPowerSeries V κ) (N : ℕ) {f : MvPowerSeries V κ}
    (hf : f ∈ varsIdeal V κ ^ N) : coeffSubstHom σ f ∈ varsIdeal V κ ^ N := by
  rw [mem_varsIdeal_pow_iff] at hf ⊢
  intro n hn
  rw [coeffSubstHom_apply, coeff_coeffSubst]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree < N := by
    have h2 : x.1.degree + x.2.degree = n.degree := by rw [← hx, map_add]
    omega
  rw [hf x.1 this, map_zero, map_zero]

end PsiC

end

end Foliation.CodimOne.Local

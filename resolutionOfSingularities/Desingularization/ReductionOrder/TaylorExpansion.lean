import Desingularization.ReductionOrder.CurryPowerSeries

namespace Desingularization.NilpotentDerivations.TaylorFlow
open MvPowerSeries

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

noncomputable def taylorVar (s : σ) : MvPowerSeries (σ ⊕ σ) R := X (Sum.inl s) + X (Sum.inr s)

lemma hasSubst_taylorVar : HasSubst (taylorVar (σ := σ) (R := R)) :=
  hasSubst_of_constantCoeff_zero fun s => by simp [taylorVar]

noncomputable def taylorExpansion : MvPowerSeries σ R →ₐ[R] MvPowerSeries (σ ⊕ σ) R := substAlgHom hasSubst_taylorVar

lemma taylorExpansion_X (s : σ) : taylorExpansion (X s : MvPowerSeries σ R) = X (Sum.inl s) + X (Sum.inr s) := by
  rw [taylorExpansion, substAlgHom_apply, subst_X hasSubst_taylorVar]; rfl

@[simp] lemma sumExponentEquiv_symm_apply_inl (J I : σ →₀ ℕ) (s : σ) : (sumExponentEquiv.symm (J, I)) (Sum.inl s) = J s := rfl
@[simp] lemma sumExponentEquiv_symm_apply_inr (J I : σ →₀ ℕ) (s : σ) : (sumExponentEquiv.symm (J, I)) (Sum.inr s) = I s := rfl

lemma single_inl_eq_sumExponentEquiv_symm (s : σ) : (Finsupp.single (Sum.inl s) 1 : σ ⊕ σ →₀ ℕ) = sumExponentEquiv.symm (Finsupp.single s 1, 0) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma single_inr_eq_sumExponentEquiv_symm (s : σ) : (Finsupp.single (Sum.inr s) 1 : σ ⊕ σ →₀ ℕ) = sumExponentEquiv.symm (0, Finsupp.single s 1) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma sumExponentEquiv_symm_le_iff (J I J' I' : σ →₀ ℕ) : sumExponentEquiv.symm (J', I') ≤ sumExponentEquiv.symm (J, I) ↔ J' ≤ J ∧ I' ≤ I := by
  constructor
  · intro h
    exact ⟨fun s => by simpa using h (Sum.inl s), fun s => by simpa using h (Sum.inr s)⟩
  · rintro ⟨h1, h2⟩ (x | x)
    · simpa using h1 x
    · simpa using h2 x

lemma sumExponentEquiv_symm_sub (J I J' I' : σ →₀ ℕ) : sumExponentEquiv.symm (J, I) - sumExponentEquiv.symm (J', I') = sumExponentEquiv.symm (J - J', I - I') := by
  ext (x | x) <;> simp

noncomputable def prodChoose (J I : σ →₀ ℕ) : R := ∏ s, ((J s + I s).choose (I s) : R)

lemma prodChoose_eq_mul_prod_erase (J I : σ →₀ ℕ) (s : σ) :
    prodChoose J I = ((J s + I s).choose (I s) : R) * ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) := by
  rw [prodChoose, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]

lemma prod_erase_choose_congr (J I J' I' : σ →₀ ℕ) (s : σ) (hJ : ∀ t, t ≠ s → J' t = J t)
    (hI : ∀ t, t ≠ s → I' t = I t) :
    ∏ t ∈ Finset.univ.erase s, ((J' t + I' t).choose (I' t) : R) =
      ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) :=
  Finset.prod_congr rfl fun t ht => by rw [hJ t (Finset.ne_of_mem_erase ht), hI t (Finset.ne_of_mem_erase ht)]

noncomputable def prodTaylorVarPow (d : σ →₀ ℕ) : MvPowerSeries (σ ⊕ σ) R := ∏ s, taylorVar s ^ d s

lemma prodTaylorVarPow_add_single (d : σ →₀ ℕ) (s : σ) : prodTaylorVarPow (R := R) (d + Finsupp.single s 1) = prodTaylorVarPow d * taylorVar s := by
  simp only [prodTaylorVarPow, Finsupp.add_apply, Finsupp.single_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single s]
  · simp
  · intro t _ ht; rw [if_neg (Ne.symm ht), pow_zero]
  · simp

lemma coeff_mul_X_inl (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (sumExponentEquiv.symm (J, I)) (Q * X (Sum.inl s)) =
      if 1 ≤ J s then coeff (sumExponentEquiv.symm (J - Finsupp.single s 1, I)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inl_eq_sumExponentEquiv_symm, mul_one]
  by_cases h : 1 ≤ J s
  · rw [if_pos ((sumExponentEquiv_symm_le_iff J I (Finsupp.single s 1) 0).2 ⟨by simpa [Finsupp.single_le_iff] using h,
      by simp⟩), if_pos h,
      sumExponentEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumExponentEquiv_symm_le_iff J I (Finsupp.single s 1) 0).1 h').1
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma coeff_mul_X_inr (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (sumExponentEquiv.symm (J, I)) (Q * X (Sum.inr s)) =
      if 1 ≤ I s then coeff (sumExponentEquiv.symm (J, I - Finsupp.single s 1)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inr_eq_sumExponentEquiv_symm, mul_one]
  by_cases h : 1 ≤ I s
  · rw [if_pos ((sumExponentEquiv_symm_le_iff J I 0 (Finsupp.single s 1)).2 ⟨by simp,
      by simpa [Finsupp.single_le_iff] using h⟩), if_pos h,
      sumExponentEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumExponentEquiv_symm_le_iff J I 0 (Finsupp.single s 1)).1 h').2
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma sub_single_one_apply (J : σ →₀ ℕ) (s t : σ) :
    (J - Finsupp.single s 1 : σ →₀ ℕ) t = if t = s then J t - 1 else J t := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : t = s
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, tsub_zero]

lemma eq_sub_single_add_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ J s) :
    d = J - Finsupp.single s 1 + I ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ J := by simpa [Finsupp.single_le_iff] using h
  rw [tsub_add_eq_add_tsub hle, eq_tsub_iff_add_eq_of_le (le_add_right hle)]

lemma eq_add_sub_single_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ I s) :
    d = J + (I - Finsupp.single s 1) ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ I := by simpa [Finsupp.single_le_iff] using h
  rw [← add_tsub_assoc_of_le hle, eq_tsub_iff_add_eq_of_le (le_add_left hle)]

theorem coeff_prodTaylorVarPow : ∀ (n : ℕ) (d J I : σ →₀ ℕ), d.degree = n →
    coeff (sumExponentEquiv.symm (J, I)) (prodTaylorVarPow (R := R) d) = if d = J + I then prodChoose J I else 0
  | 0, d, J, I, hd => by
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
    subst hd0
    simp only [prodTaylorVarPow, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [coeff_one]
    by_cases h : J = 0 ∧ I = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [prodChoose]
    · have h1 : sumExponentEquiv.symm (J, I) ≠ 0 := fun h' => h (by
        have h0 : (sumExponentEquiv (σ := σ) (τ := σ)) 0 = (0, 0) := by ext <;> simp
        have := congrArg sumExponentEquiv h'; rw [Equiv.apply_symm_apply, h0] at this
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)
      have h2 : (0 : σ →₀ ℕ) ≠ J + I := fun h' => h (by
        have := (add_eq_zero.1 h'.symm); exact this)
      rw [if_neg h1, if_neg h2]
  | n + 1, d, J, I, hd => by
    obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra hc; push Not at hc
      have : d = 0 := Finsupp.ext hc
      rw [this, map_zero] at hd; omega
    set d' := d - Finsupp.single s 1 with hd'
    have hdd : d = d' + Finsupp.single s 1 := by
      rw [hd', tsub_add_cancel_of_le]; simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 hs
    have hdeg : d'.degree = n := by
      have := congrArg Finsupp.degree hdd; rw [map_add, Finsupp.degree_single] at this; omega
    have IH := coeff_prodTaylorVarPow n d'
    rw [hdd, prodTaylorVarPow_add_single, taylorVar, mul_add, map_add, coeff_mul_X_inl, coeff_mul_X_inr]
    by_cases hE : d' + Finsupp.single s 1 = J + I
    · rw [if_pos hE]
      have hs' : 1 ≤ J s + I s := by
        have := congrArg (fun f => f s) hE; simp at this; omega
      rcases Nat.eq_zero_or_pos (J s) with hJ | hJ <;> rcases Nat.eq_zero_or_pos (I s) with hI | hI <;>
        try replace hJ : 1 ≤ J s := hJ
      all_goals try replace hI : 1 ≤ I s := hI
      · omega
      · rw [if_neg (by omega), if_pos hI, IH _ _ hdeg, if_pos ((eq_add_sub_single_iff hI).2 hE), zero_add,
          prodChoose_eq_mul_prod_erase J I s, prodChoose_eq_mul_prod_erase J (I - Finsupp.single s 1) s,
          prod_erase_choose_congr J I J (I - Finsupp.single s 1) s (fun _ _ => rfl)
            (fun t ht => by rw [sub_single_one_apply, if_neg ht]), sub_single_one_apply, if_pos rfl, hJ]
        simp
      · rw [if_pos hJ, if_neg (by omega), IH _ _ hdeg, if_pos ((eq_sub_single_add_iff hJ).2 hE), add_zero,
          prodChoose_eq_mul_prod_erase J I s, prodChoose_eq_mul_prod_erase (J - Finsupp.single s 1) I s,
          prod_erase_choose_congr J I (J - Finsupp.single s 1) I s
            (fun t ht => by rw [sub_single_one_apply, if_neg ht]) (fun _ _ => rfl), sub_single_one_apply,
          if_pos rfl, hI]
        simp
      · rw [if_pos hJ, if_pos hI, IH _ _ hdeg, IH _ _ hdeg, if_pos ((eq_sub_single_add_iff hJ).2 hE),
          if_pos ((eq_add_sub_single_iff hI).2 hE), prodChoose_eq_mul_prod_erase J I s, prodChoose_eq_mul_prod_erase (J - Finsupp.single s 1) I s,
          prodChoose_eq_mul_prod_erase J (I - Finsupp.single s 1) s,
          prod_erase_choose_congr J I (J - Finsupp.single s 1) I s
            (fun t ht => by rw [sub_single_one_apply, if_neg ht]) (fun _ _ => rfl),
          prod_erase_choose_congr J I J (I - Finsupp.single s 1) s (fun _ _ => rfl)
            (fun t ht => by rw [sub_single_one_apply, if_neg ht]),
          sub_single_one_apply, if_pos rfl, sub_single_one_apply, if_pos rfl, ← add_mul]
        congr 1
        obtain ⟨a, ha⟩ : ∃ a, J s = a + 1 := ⟨J s - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, I s = b + 1 := ⟨I s - 1, by omega⟩
        rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel, ← Nat.cast_add]
        congr 1
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ',
          show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring, add_comm]
    · rw [if_neg hE]
      have h1 : (if 1 ≤ J s then coeff (sumExponentEquiv.symm (J - Finsupp.single s 1, I)) (prodTaylorVarPow (R := R) d') else 0) = 0 := by
        split_ifs with hJ
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_sub_single_add_iff hJ).1 h))]
        · rfl
      have h2 : (if 1 ≤ I s then coeff (sumExponentEquiv.symm (J, I - Finsupp.single s 1)) (prodTaylorVarPow (R := R) d') else 0) = 0 := by
        split_ifs with hI
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_add_sub_single_iff hI).1 h))]
        · rfl
      rw [h1, h2, add_zero]

theorem coeff_taylorExpansion (f : MvPowerSeries σ R) (J I : σ →₀ ℕ) :
    coeff (sumExponentEquiv.symm (J, I)) (taylorExpansion f) = prodChoose J I * coeff (J + I) f := by
  rw [taylorExpansion, substAlgHom_apply, coeff_subst hasSubst_taylorVar, finsum_eq_single _ (J + I)]
  · rw [show ((J + I).prod fun s e => taylorVar s ^ e) = prodTaylorVarPow (R := R) (J + I) from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_prodTaylorVarPow _ _ J I rfl, if_pos rfl, smul_eq_mul,
      mul_comm]
  · intro d hd
    rw [show (d.prod fun s e => taylorVar s ^ e) = prodTaylorVarPow (R := R) d from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_prodTaylorVarPow _ _ J I rfl, if_neg hd, smul_zero]

end

end Desingularization.NilpotentDerivations.TaylorFlow

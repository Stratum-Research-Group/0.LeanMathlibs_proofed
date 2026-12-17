import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PowerSeriesOrder
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

noncomputable def taylorExpansion (s : σ) : MvPowerSeries (σ ⊕ σ) R := X (Sum.inl s) + X (Sum.inr s)

lemma hasSubst_taylor : HasSubst (taylorExpansion (σ := σ) (R := R)) :=
  hasSubst_of_constantCoeff_zero fun s => by simp [taylorExpansion]

noncomputable def secondOrderTaylor : MvPowerSeries σ R →ₐ[R] MvPowerSeries (σ ⊕ σ) R := substAlgHom hasSubst_taylor

lemma taylorTwoVar_X (s : σ) : secondOrderTaylor (X s : MvPowerSeries σ R) = X (Sum.inl s) + X (Sum.inr s) := by
  rw [secondOrderTaylor, substAlgHom_apply, subst_X hasSubst_taylor]; rfl

@[simp] lemma sumEquiv_symm_inl (J I : σ →₀ ℕ) (s : σ) : (sumEquiv.symm (J, I)) (Sum.inl s) = J s := rfl
@[simp] lemma sumEquiv_symm_inr (J I : σ →₀ ℕ) (s : σ) : (sumEquiv.symm (J, I)) (Sum.inr s) = I s := rfl

lemma single_inl_eq (s : σ) : (Finsupp.single (Sum.inl s) 1 : σ ⊕ σ →₀ ℕ) = sumEquiv.symm (Finsupp.single s 1, 0) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma single_inr_eq (s : σ) : (Finsupp.single (Sum.inr s) 1 : σ ⊕ σ →₀ ℕ) = sumEquiv.symm (0, Finsupp.single s 1) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma sumEquiv_symm_le (J I J' I' : σ →₀ ℕ) : sumEquiv.symm (J', I') ≤ sumEquiv.symm (J, I) ↔ J' ≤ J ∧ I' ≤ I := by
  constructor
  · intro h
    exact ⟨fun s => by simpa using h (Sum.inl s), fun s => by simpa using h (Sum.inr s)⟩
  · rintro ⟨h1, h2⟩ (x | x)
    · simpa using h1 x
    · simpa using h2 x

lemma sumEquiv_symm_sub (J I J' I' : σ →₀ ℕ) : sumEquiv.symm (J, I) - sumEquiv.symm (J', I') = sumEquiv.symm (J - J', I - I') := by
  ext (x | x) <;> simp

noncomputable def comparisonMap (J I : σ →₀ ℕ) : R := ∏ s, ((J s + I s).choose (I s) : R)

lemma coeff_split_sum (J I : σ →₀ ℕ) (s : σ) :
    comparisonMap J I = ((J s + I s).choose (I s) : R) * ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) := by
  rw [comparisonMap, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]

lemma prod_erase_congr (J I J' I' : σ →₀ ℕ) (s : σ) (hJ : ∀ t, t ≠ s → J' t = J t)
    (hI : ∀ t, t ≠ s → I' t = I t) :
    ∏ t ∈ Finset.univ.erase s, ((J' t + I' t).choose (I' t) : R) =
      ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) :=
  Finset.prod_congr rfl fun t ht => by rw [hJ t (Finset.ne_of_mem_erase ht), hI t (Finset.ne_of_mem_erase ht)]

noncomputable def projection (d : σ →₀ ℕ) : MvPowerSeries (σ ⊕ σ) R := ∏ s, taylorExpansion s ^ d s

lemma partialProduct_succ (d : σ →₀ ℕ) (s : σ) : projection (R := R) (d + Finsupp.single s 1) = projection d * taylorExpansion s := by
  simp only [projection, Finsupp.add_apply, Finsupp.single_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single s]
  · simp
  · intro t _ ht; rw [if_neg (Ne.symm ht), pow_zero]
  · simp

lemma coeff_mul_X_inl (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (sumEquiv.symm (J, I)) (Q * X (Sum.inl s)) =
      if 1 ≤ J s then coeff (sumEquiv.symm (J - Finsupp.single s 1, I)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inl_eq, mul_one]
  by_cases h : 1 ≤ J s
  · rw [if_pos ((sumEquiv_symm_le J I (Finsupp.single s 1) 0).2 ⟨by simpa [Finsupp.single_le_iff] using h,
      by simp⟩), if_pos h,
      sumEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumEquiv_symm_le J I (Finsupp.single s 1) 0).1 h').1
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma coeff_mul_X_inr (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (sumEquiv.symm (J, I)) (Q * X (Sum.inr s)) =
      if 1 ≤ I s then coeff (sumEquiv.symm (J, I - Finsupp.single s 1)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inr_eq, mul_one]
  by_cases h : 1 ≤ I s
  · rw [if_pos ((sumEquiv_symm_le J I 0 (Finsupp.single s 1)).2 ⟨by simp,
      by simpa [Finsupp.single_le_iff] using h⟩), if_pos h,
      sumEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumEquiv_symm_le J I 0 (Finsupp.single s 1)).1 h').2
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma sub_single_apply (J : σ →₀ ℕ) (s t : σ) :
    (J - Finsupp.single s 1 : σ →₀ ℕ) t = if t = s then J t - 1 else J t := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : t = s
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, tsub_zero]

lemma eq_sub_add_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ J s) :
    d = J - Finsupp.single s 1 + I ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ J := by simpa [Finsupp.single_le_iff] using h
  rw [tsub_add_eq_add_tsub hle, eq_tsub_iff_add_eq_of_le (le_add_right hle)]

lemma eq_add_sub_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ I s) :
    d = J + (I - Finsupp.single s 1) ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ I := by simpa [Finsupp.single_le_iff] using h
  rw [← add_tsub_assoc_of_le hle, eq_tsub_iff_add_eq_of_le (le_add_left hle)]

theorem coeff_partialProduct : ∀ (n : ℕ) (d J I : σ →₀ ℕ), d.degree = n →
    coeff (sumEquiv.symm (J, I)) (projection (R := R) d) = if d = J + I then comparisonMap J I else 0
  | 0, d, J, I, hd => by
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
    subst hd0
    simp only [projection, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [coeff_one]
    by_cases h : J = 0 ∧ I = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [comparisonMap]
    · have h1 : sumEquiv.symm (J, I) ≠ 0 := fun h' => h (by
        have h0 : (sumEquiv (σ := σ) (τ := σ)) 0 = (0, 0) := by ext <;> simp
        have := congrArg sumEquiv h'; rw [Equiv.apply_symm_apply, h0] at this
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
    have IH := coeff_partialProduct n d'
    rw [hdd, partialProduct_succ, taylorExpansion, mul_add, map_add, coeff_mul_X_inl, coeff_mul_X_inr]
    by_cases hE : d' + Finsupp.single s 1 = J + I
    · rw [if_pos hE]
      have hs' : 1 ≤ J s + I s := by
        have := congrArg (fun f => f s) hE; simp at this; omega
      rcases Nat.eq_zero_or_pos (J s) with hJ | hJ <;> rcases Nat.eq_zero_or_pos (I s) with hI | hI <;>
        try replace hJ : 1 ≤ J s := hJ
      all_goals try replace hI : 1 ≤ I s := hI
      · omega
      · rw [if_neg (by omega), if_pos hI, IH _ _ hdeg, if_pos ((eq_add_sub_iff hI).2 hE), zero_add,
          coeff_split_sum J I s, coeff_split_sum J (I - Finsupp.single s 1) s,
          prod_erase_congr J I J (I - Finsupp.single s 1) s (fun _ _ => rfl)
            (fun t ht => by rw [sub_single_apply, if_neg ht]), sub_single_apply, if_pos rfl, hJ]
        simp
      · rw [if_pos hJ, if_neg (by omega), IH _ _ hdeg, if_pos ((eq_sub_add_iff hJ).2 hE), add_zero,
          coeff_split_sum J I s, coeff_split_sum (J - Finsupp.single s 1) I s,
          prod_erase_congr J I (J - Finsupp.single s 1) I s
            (fun t ht => by rw [sub_single_apply, if_neg ht]) (fun _ _ => rfl), sub_single_apply,
          if_pos rfl, hI]
        simp
      · rw [if_pos hJ, if_pos hI, IH _ _ hdeg, IH _ _ hdeg, if_pos ((eq_sub_add_iff hJ).2 hE),
          if_pos ((eq_add_sub_iff hI).2 hE), coeff_split_sum J I s, coeff_split_sum (J - Finsupp.single s 1) I s,
          coeff_split_sum J (I - Finsupp.single s 1) s,
          prod_erase_congr J I (J - Finsupp.single s 1) I s
            (fun t ht => by rw [sub_single_apply, if_neg ht]) (fun _ _ => rfl),
          prod_erase_congr J I J (I - Finsupp.single s 1) s (fun _ _ => rfl)
            (fun t ht => by rw [sub_single_apply, if_neg ht]),
          sub_single_apply, if_pos rfl, sub_single_apply, if_pos rfl, ← add_mul]
        congr 1
        obtain ⟨a, ha⟩ : ∃ a, J s = a + 1 := ⟨J s - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, I s = b + 1 := ⟨I s - 1, by omega⟩
        rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel, ← Nat.cast_add]
        congr 1
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ',
          show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring, add_comm]
    · rw [if_neg hE]
      have h1 : (if 1 ≤ J s then coeff (sumEquiv.symm (J - Finsupp.single s 1, I)) (projection (R := R) d') else 0) = 0 := by
        split_ifs with hJ
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_sub_add_iff hJ).1 h))]
        · rfl
      have h2 : (if 1 ≤ I s then coeff (sumEquiv.symm (J, I - Finsupp.single s 1)) (projection (R := R) d') else 0) = 0 := by
        split_ifs with hI
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_add_sub_iff hI).1 h))]
        · rfl
      rw [h1, h2, add_zero]

theorem coeff_taylorTwoVar (f : MvPowerSeries σ R) (J I : σ →₀ ℕ) :
    coeff (sumEquiv.symm (J, I)) (secondOrderTaylor f) = comparisonMap J I * coeff (J + I) f := by
  rw [secondOrderTaylor, substAlgHom_apply, coeff_subst hasSubst_taylor, finsum_eq_single _ (J + I)]
  · rw [show ((J + I).prod fun s e => taylorExpansion s ^ e) = projection (R := R) (J + I) from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_partialProduct _ _ J I rfl, if_pos rfl, smul_eq_mul,
      mul_comm]
  · intro d hd
    rw [show (d.prod fun s e => taylorExpansion s ^ e) = projection (R := R) d from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_partialProduct _ _ J I rfl, if_neg hd, smul_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory

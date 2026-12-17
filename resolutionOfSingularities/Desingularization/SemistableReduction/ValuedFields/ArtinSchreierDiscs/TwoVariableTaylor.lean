import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open MvPowerSeries

section
variable {σ τ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev seriesEval : (σ ⊕ τ →₀ ℕ) ≃ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

lemma sumEquiv_add (U V : σ ⊕ τ →₀ ℕ) : seriesEval (U + V) = seriesEval U + seriesEval V := by
  ext x <;> simp

lemma sumEquiv_symm_add (a b : (σ →₀ ℕ) × (τ →₀ ℕ)) :
    (seriesEval (σ := σ) (τ := τ)).symm (a + b) = seriesEval.symm a + seriesEval.symm b := by
  apply (seriesEval (σ := σ) (τ := τ)).injective
  rw [sumEquiv_add]
  simp only [Equiv.apply_symm_apply]

lemma coeff_decomposition_eq [DecidableEq σ] [DecidableEq τ] {F G : MvPowerSeries (σ ⊕ τ) R} (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (seriesEval.symm (J, I)), coeff x.1 F * coeff x.2 G =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal J,
        coeff (seriesEval.symm (z.1, y.1)) F * coeff (seriesEval.symm (z.2, y.2)) G := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun yz => (seriesEval.symm (yz.2.1, yz.1.1), seriesEval.symm (yz.2.2, yz.1.2)))
    (fun x => (((seriesEval x.1).2, (seriesEval x.2).2), ((seriesEval x.1).1, (seriesEval x.2).1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumEquiv_symm_add, Prod.mk_add_mk, h.1, h.2]
  · rintro ⟨x1, x2⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    have h' := congrArg seriesEval h
    rw [sumEquiv_add, Equiv.apply_symm_apply] at h'
    exact ⟨by simpa using congrArg Prod.snd h', by simpa using congrArg Prod.fst h'⟩
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _
    simp
  · rintro ⟨x1, x2⟩ _
    simp
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _
    rfl

noncomputable def curryEquiv : MvPowerSeries (σ ⊕ τ) R ≃+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun F := fun I J => coeff (seriesEval.symm (J, I)) F
  invFun G := fun U => coeff (seriesEval U).1 (coeff (seriesEval U).2 G)
  left_inv F := by
    ext U
    show coeff (seriesEval.symm ((seriesEval U).1, (seriesEval U).2)) F = coeff U F
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv G := by
    ext I J
    show coeff (seriesEval (seriesEval.symm (J, I))).1 (coeff (seriesEval (seriesEval.symm (J, I))).2 G) = coeff J (coeff I G)
    rw [Equiv.apply_symm_apply]
  map_add' F G := by
    ext I J
    show coeff (seriesEval.symm (J, I)) (F + G) = coeff (seriesEval.symm (J, I)) F + coeff (seriesEval.symm (J, I)) G
    rw [map_add]
  map_mul' F G := by
    classical
    ext I J
    have key : ∀ A B : MvPowerSeries τ (MvPowerSeries σ R),
        (∀ I J, coeff J (coeff I A) = coeff (seriesEval.symm (J, I)) F) →
        (∀ I J, coeff J (coeff I B) = coeff (seriesEval.symm (J, I)) G) →
        coeff (seriesEval.symm (J, I)) (F * G) = coeff J (coeff I (A * B)) := by
      intro A B hA hB
      rw [coeff_mul, coeff_mul, map_sum]
      simp_rw [coeff_mul, hA, hB]
      exact coeff_decomposition_eq I J
    exact key _ _ (fun _ _ => rfl) (fun _ _ => rfl)

lemma curryEquiv_coeff (F : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff J (coeff I (curryEquiv F)) = coeff (seriesEval.symm (J, I)) F := rfl

lemma curryEquiv_symm_coeff (G : MvPowerSeries τ (MvPowerSeries σ R)) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff (seriesEval.symm (J, I)) (curryEquiv.symm G) = coeff J (coeff I G) := by
  rw [← curryEquiv_coeff, RingEquiv.apply_symm_apply]

end

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

noncomputable def taylorAlgHom (s : σ) : MvPowerSeries (σ ⊕ σ) R := X (Sum.inl s) + X (Sum.inr s)

lemma hasSubst_taylorIncrement : HasSubst (taylorAlgHom (σ := σ) (R := R)) :=
  hasSubst_of_constantCoeff_zero fun s => by simp [taylorAlgHom]

noncomputable def taylorSecondOrder : MvPowerSeries σ R →ₐ[R] MvPowerSeries (σ ⊕ σ) R := substAlgHom hasSubst_taylorIncrement

@[simp] lemma sumEquiv_symm_inl (J I : σ →₀ ℕ) (s : σ) : (seriesEval.symm (J, I)) (Sum.inl s) = J s := rfl
@[simp] lemma sumEquiv_symm_inr (J I : σ →₀ ℕ) (s : σ) : (seriesEval.symm (J, I)) (Sum.inr s) = I s := rfl

lemma single_inl_eq (s : σ) : (Finsupp.single (Sum.inl s) 1 : σ ⊕ σ →₀ ℕ) = seriesEval.symm (Finsupp.single s 1, 0) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma single_inr_eq (s : σ) : (Finsupp.single (Sum.inr s) 1 : σ ⊕ σ →₀ ℕ) = seriesEval.symm (0, Finsupp.single s 1) := by
  ext (x | x) <;> simp [Finsupp.single_apply]

lemma sumEquiv_symm_le (J I J' I' : σ →₀ ℕ) : seriesEval.symm (J', I') ≤ seriesEval.symm (J, I) ↔ J' ≤ J ∧ I' ≤ I := by
  constructor
  · intro h
    exact ⟨fun s => by simpa using h (Sum.inl s), fun s => by simpa using h (Sum.inr s)⟩
  · rintro ⟨h1, h2⟩ (x | x)
    · simpa using h1 x
    · simpa using h2 x

lemma sumEquiv_symm_sub (J I J' I' : σ →₀ ℕ) : seriesEval.symm (J, I) - seriesEval.symm (J', I') = seriesEval.symm (J - J', I - I') := by
  ext (x | x) <;> simp

noncomputable def jacobianCoeff (J I : σ →₀ ℕ) : R := ∏ s, ((J s + I s).choose (I s) : R)

lemma coeff_split_sum_index (J I : σ →₀ ℕ) (s : σ) :
    jacobianCoeff J I = ((J s + I s).choose (I s) : R) * ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) := by
  rw [jacobianCoeff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]

lemma prod_erase_congr (J I J' I' : σ →₀ ℕ) (s : σ) (hJ : ∀ t, t ≠ s → J' t = J t)
    (hI : ∀ t, t ≠ s → I' t = I t) :
    ∏ t ∈ Finset.univ.erase s, ((J' t + I' t).choose (I' t) : R) =
      ∏ t ∈ Finset.univ.erase s, ((J t + I t).choose (I t) : R) :=
  Finset.prod_congr rfl fun t ht => by
    rw [hJ t (Finset.ne_of_mem_erase ht), hI t (Finset.ne_of_mem_erase ht)]

noncomputable def projection (d : σ →₀ ℕ) : MvPowerSeries (σ ⊕ σ) R := ∏ s, taylorAlgHom s ^ d s

lemma truncatedProduct_succ (d : σ →₀ ℕ) (s : σ) : projection (R := R) (d + Finsupp.single s 1) = projection d * taylorAlgHom s := by
  simp only [projection, Finsupp.add_apply, Finsupp.single_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single s]
  · simp
  · intro t _ ht
    rw [if_neg (Ne.symm ht), pow_zero]
  · simp

lemma coeff_mul_X_inl (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (seriesEval.symm (J, I)) (Q * X (Sum.inl s)) =
      if 1 ≤ J s then coeff (seriesEval.symm (J - Finsupp.single s 1, I)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inl_eq, mul_one]
  by_cases h : 1 ≤ J s
  · rw [if_pos ((sumEquiv_symm_le J I (Finsupp.single s 1) 0).2 ⟨by simpa [Finsupp.single_le_iff] using h,
      by simp⟩), if_pos h, sumEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumEquiv_symm_le J I (Finsupp.single s 1) 0).1 h').1
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma coeff_mul_X_inr (Q : MvPowerSeries (σ ⊕ σ) R) (J I : σ →₀ ℕ) (s : σ) :
    coeff (seriesEval.symm (J, I)) (Q * X (Sum.inr s)) =
      if 1 ≤ I s then coeff (seriesEval.symm (J, I - Finsupp.single s 1)) Q else 0 := by
  rw [X_def, coeff_mul_monomial, single_inr_eq, mul_one]
  by_cases h : 1 ≤ I s
  · rw [if_pos ((sumEquiv_symm_le J I 0 (Finsupp.single s 1)).2 ⟨by simp,
      by simpa [Finsupp.single_le_iff] using h⟩), if_pos h, sumEquiv_symm_sub, tsub_zero]
  · rw [if_neg (fun h' => h (by
      have := ((sumEquiv_symm_le J I 0 (Finsupp.single s 1)).1 h').2
      simpa [Finsupp.single_le_iff] using this)), if_neg h]

lemma sub_single_apply (J : σ →₀ ℕ) (s t : σ) :
    (J - Finsupp.single s 1 : σ →₀ ℕ) t = if t = s then J t - 1 else J t := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : t = s
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h, tsub_zero]

lemma eq_sub_add_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ J s) :
    d = J - Finsupp.single s 1 + I ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ J := by simpa [Finsupp.single_le_iff] using h
  rw [tsub_add_eq_add_tsub hle, eq_tsub_iff_add_eq_of_le (le_add_right hle)]

lemma eq_add_sub_iff {d J I : σ →₀ ℕ} {s : σ} (h : 1 ≤ I s) :
    d = J + (I - Finsupp.single s 1) ↔ d + Finsupp.single s 1 = J + I := by
  have hle : Finsupp.single s 1 ≤ I := by simpa [Finsupp.single_le_iff] using h
  rw [← add_tsub_assoc_of_le hle, eq_tsub_iff_add_eq_of_le (le_add_left hle)]

theorem coeff_truncatedProduct : ∀ (n : ℕ) (d J I : σ →₀ ℕ), d.degree = n →
    coeff (seriesEval.symm (J, I)) (projection (R := R) d) = if d = J + I then jacobianCoeff J I else 0
  | 0, d, J, I, hd => by
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
    subst hd0
    simp only [projection, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [coeff_one]
    by_cases h : J = 0 ∧ I = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [jacobianCoeff]
    · have h1 : seriesEval.symm (J, I) ≠ 0 := fun h' => h (by
        have h0 : (seriesEval (σ := σ) (τ := σ)) 0 = (0, 0) := by ext <;> simp
        have := congrArg seriesEval h'; rw [Equiv.apply_symm_apply, h0] at this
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
    have IH := coeff_truncatedProduct n d'
    rw [hdd, truncatedProduct_succ, taylorAlgHom, mul_add, map_add, coeff_mul_X_inl, coeff_mul_X_inr]
    by_cases hE : d' + Finsupp.single s 1 = J + I
    · rw [if_pos hE]
      have hs' : 1 ≤ J s + I s := by
        have := congrArg (fun f => f s) hE; simp at this; omega
      rcases Nat.eq_zero_or_pos (J s) with hJ | hJ <;> rcases Nat.eq_zero_or_pos (I s) with hI | hI <;>
        try replace hJ : 1 ≤ J s := hJ
      all_goals try replace hI : 1 ≤ I s := hI
      · omega
      · rw [if_neg (by omega), if_pos hI, IH _ _ hdeg, if_pos ((eq_add_sub_iff hI).2 hE), zero_add,
          coeff_split_sum_index J I s, coeff_split_sum_index J (I - Finsupp.single s 1) s,
          prod_erase_congr J I J (I - Finsupp.single s 1) s (fun _ _ => rfl)
            (fun t ht => by rw [sub_single_apply, if_neg ht]), sub_single_apply, if_pos rfl, hJ]
        simp
      · rw [if_pos hJ, if_neg (by omega), IH _ _ hdeg, if_pos ((eq_sub_add_iff hJ).2 hE), add_zero,
          coeff_split_sum_index J I s, coeff_split_sum_index (J - Finsupp.single s 1) I s,
          prod_erase_congr J I (J - Finsupp.single s 1) I s
            (fun t ht => by rw [sub_single_apply, if_neg ht]) (fun _ _ => rfl), sub_single_apply,
          if_pos rfl, hI]
        simp
      · rw [if_pos hJ, if_pos hI, IH _ _ hdeg, IH _ _ hdeg, if_pos ((eq_sub_add_iff hJ).2 hE),
          if_pos ((eq_add_sub_iff hI).2 hE), coeff_split_sum_index J I s, coeff_split_sum_index (J - Finsupp.single s 1) I s,
          coeff_split_sum_index J (I - Finsupp.single s 1) s,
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
      have h1 : (if 1 ≤ J s then coeff (seriesEval.symm (J - Finsupp.single s 1, I)) (projection (R := R) d') else 0) = 0 := by
        split_ifs with hJ
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_sub_add_iff hJ).1 h))]
        · rfl
      have h2 : (if 1 ≤ I s then coeff (seriesEval.symm (J, I - Finsupp.single s 1)) (projection (R := R) d') else 0) = 0 := by
        split_ifs with hI
        · rw [IH _ _ hdeg, if_neg (fun h => hE ((eq_add_sub_iff hI).1 h))]
        · rfl
      rw [h1, h2, add_zero]

theorem coeff_taylorTwoVar (f : MvPowerSeries σ R) (J I : σ →₀ ℕ) :
    coeff (seriesEval.symm (J, I)) (taylorSecondOrder f) = jacobianCoeff J I * coeff (J + I) f := by
  rw [taylorSecondOrder, substAlgHom_apply, coeff_subst hasSubst_taylorIncrement, finsum_eq_single _ (J + I)]
  · rw [show ((J + I).prod fun s e => taylorAlgHom s ^ e) = projection (R := R) (J + I) from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_truncatedProduct _ _ J I rfl, if_pos rfl, smul_eq_mul,
      mul_comm]
  · intro d hd
    rw [show (d.prod fun s e => taylorAlgHom s ^ e) = projection (R := R) d from
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), coeff_truncatedProduct _ _ J I rfl, if_neg hd, smul_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

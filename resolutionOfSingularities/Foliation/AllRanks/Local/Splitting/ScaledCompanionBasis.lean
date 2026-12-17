import Foliation.AllRanks.Local.Splitting.TraceLatticeChange
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.AllRanks.Local.SplittingOperator.StrictValuationGrowth

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations SplittingOperator Statement Matrix Splitting

section

section Val
variable {Ω : Type u} [NormedField Ω]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem nu_eq_coe_addValReal {a : Ω} (ha : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := by
  simp only [addVal, ha, if_false, addValReal]

theorem addValReal_mul {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  simp only [addValReal, norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]; ring

theorem addValReal_div {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a / b) = addValReal a - addValReal b := by
  simp only [addValReal, norm_div, Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]; ring

theorem nu_div_eq_sub (a : Ω) {b : Ω} (hb : b ≠ 0) : addVal (a / b) = addVal a - addVal b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_div, nu_zero_eq_top, nu_eq_coe_addValReal hb, EReal.top_sub_coe]
  · rw [nu_eq_coe_addValReal (div_ne_zero ha hb), nu_eq_coe_addValReal ha, nu_eq_coe_addValReal hb, addValReal_div ha hb, EReal.coe_sub]

end Val

section Frame
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}

theorem intCast_mul_mem_divisibleValueGroup {s₀ : ℝ} (hs : s₀ ∈ divisibleValueGroup K) (z : ℤ) : (z : ℝ) * s₀ ∈ divisibleValueGroup K := by
  simpa [zsmul_eq_mul] using zsmul_mem hs z

theorem xpow_mul_xpow_of_add {F : MonomialFrame K} (hF : F.IsMonomialFrame) {a b c : ℝ} (ha : a ∈ divisibleValueGroup K) (hb : b ∈ divisibleValueGroup K)
    (h : a + b = c) : F.valuePow a * F.valuePow b = F.valuePow c := by
  rw [← h, hF.valuePow_add a ha b hb]

theorem norm_xpow_eq_exp {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 (hF.valuePow_ne_zero γ hγ)
  simp only [addValReal] at h1
  rw [← Real.exp_log hpos]; congr 1; linarith

end Frame
end

section

section Tri
variable {K' : Type u} [Field K']

theorem vecMul_injective_of_linearIndependent {d q : ℕ} {E : Matrix (Fin d) (Fin q) K'} (hE : LinearIndependent K' E) {c c' : Fin d → K'}
    (h : c ᵥ* E = c' ᵥ* E) : c = c' := by
  have h0 : ∑ i, (c - c') i • E i = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← Matrix.vecMul_eq_sum, h, sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hE _ h0 i)

theorem exists_vecMul_flag [IsAlgClosed K'] {q : ℕ} (B : Matrix (Fin q) (Fin q) K') : ∀ m : ℕ, m ≤ q →
    ∃ v : Fin m → (Fin q → K'), LinearIndependent K' v ∧
      ∀ i : Fin m, ∃ c : Fin m → K', (∀ j, i < j → c j = 0) ∧ v i ᵥ* B = ∑ j, c j • v j := by
  intro m
  induction m with
  | zero => intro _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, hli, hv⟩ := ih (by omega)
    let W := Submodule.span K' (Set.range v)
    let f : Module.End K' (Fin q → K') := Matrix.vecMulLinear B
    have hW : W ≤ W.comap f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, -, hc⟩ := hv i
      show v i ᵥ* B ∈ W
      rw [hc]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hWtop : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank K' W = Fintype.card (Fin m) := finrank_span_eq_card hli
      rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
    have : Nontrivial ((Fin q → K') ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hWtop
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (W.mapQ W f hW)
    obtain ⟨ub, hub⟩ := hμ.exists_hasEigenvector
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W ub
    have hfu : u ᵥ* B - μ • u ∈ W := by
      have := hub.apply_eq_smul
      rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at this
      exact this
    have hu : u ∉ Submodule.span K' (Set.range v) := fun h => hub.2 ((Submodule.Quotient.mk_eq_zero W).2 h)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K').1 hfu
    refine ⟨Fin.snoc v u, linearIndependent_finSnoc.2 ⟨hli, hu⟩, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine ⟨Fin.snoc d μ, fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), ?_⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hd, sub_add_cancel]
    · obtain ⟨c, hc0, hc⟩ := hv i'
      refine ⟨Fin.snoc c 0, fun j hj => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
        · intro _; simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
          exact hc0 j' (Fin.castSucc_lt_castSucc_iff.1 hj')
      · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hc

theorem exists_lowerTriangular_conj [IsAlgClosed K'] {q : ℕ} (B : Matrix (Fin q) (Fin q) K') :
    ∃ P : Matrix (Fin q) (Fin q) K', IsUnit P.det ∧ (∀ i j : Fin q, i < j → (P * B * P⁻¹) i j = 0) ∧
      B.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((P * B * P⁻¹) i i)) := by
  obtain ⟨v₀, hli₀, hv⟩ := exists_vecMul_flag B q le_rfl
  let v : Matrix (Fin q) (Fin q) K' := Matrix.of v₀
  have hli : LinearIndependent K' (fun i => v i) := hli₀
  have hPu : IsUnit v := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hP : IsUnit v.det := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  have hlow : ∀ i j : Fin q, i < j → (v * B * v⁻¹) i j = 0 := by
    intro i j hij
    obtain ⟨c, hc0, hc⟩ := hv i
    have hTP : v * B * v⁻¹ * v = v * B := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
    have h1 : (v * B * v⁻¹) i ᵥ* v = c ᵥ* v := by
      have e1 : (v * B * v⁻¹) i ᵥ* v = (v * B * v⁻¹ * v) i := rfl
      have e2 : (v * B) i = v₀ i ᵥ* B := rfl
      rw [e1, hTP, e2, hc, Matrix.vecMul_eq_sum]; rfl
    have h2 := vecMul_injective_of_linearIndependent (E := v) hli h1
    rw [congrFun h2 j]
    exact hc0 j hij
  refine ⟨v, hP, hlow, ?_⟩
  have hcp : (v * B * v⁻¹).charpoly = B.charpoly := by
    have := Matrix.charpoly_units_conj hPu.unit B
    rwa [IsUnit.unit_spec] at this
  have htri : (v * B * v⁻¹)ᵀ.IsUpperTriangular := fun a b hab => hlow b a hab
  rw [← hcp, ← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ htri]
  rfl

theorem isRoot_prod_X_sub_C {q : ℕ} (d : Fin q → K') (i : Fin q) :
    (∏ l, (Polynomial.X - Polynomial.C (d l))).IsRoot (d i) := by
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem eq_of_isRoot_prod_X_sub_C {q : ℕ} (d : Fin q → K') {μ : K'} (h : (∏ l, (Polynomial.X - Polynomial.C (d l))).IsRoot μ) :
    ∃ i, μ = d i := by
  rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

end Tri

section Small2
variable {Ω : Type u} [NormedField Ω]

theorem exists_nonzero_norm_lt (hnt : ∃ a : Ω, a ≠ 0 ∧ ‖a‖ ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Ω, π ≠ 0 ∧ ‖π‖ ≤ 1 ∧ ‖π‖ < δ := by
  obtain ⟨a, ha0, ha1⟩ := hnt
  obtain ⟨b, hb0, hb1⟩ : ∃ b : Ω, b ≠ 0 ∧ ‖b‖ < 1 := by
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hb1
  refine ⟨b ^ (n + 1), pow_ne_zero _ hb0, ?_, ?_⟩
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb1.le
  · rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hb1.le (Nat.le_succ n)) hn

theorem diagonal_pow_conj_apply {q : ℕ} (π : Ω) (T : Matrix (Fin q) (Fin q) Ω) (i j : Fin q) :
    (diagonal (fun l : Fin q => π ^ (l : ℕ)) * T * diagonal (fun l : Fin q => (π ^ (l : ℕ))⁻¹)) i j =
      π ^ (i : ℕ) * T i j * (π ^ (j : ℕ))⁻¹ := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem exists_lowerTriangular_conj_small [IsAlgClosed Ω] (hnt : ∃ a : Ω, a ≠ 0 ∧ ‖a‖ ≠ 1) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ (∀ i j : Fin q, i < j → (P * B * P⁻¹) i j = 0) ∧
      B.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((P * B * P⁻¹) i i)) ∧
      ∀ i j : Fin q, j < i → ‖(P * B * P⁻¹) i j‖ ≤ ε := by
  obtain ⟨P, hP, hlow, hroot⟩ := exists_lowerTriangular_conj B
  set T := P * B * P⁻¹ with hT
  set M : ℝ := 1 + ∑ i, ∑ j, ‖T i j‖ with hM
  have hsum0 : 0 ≤ ∑ i, ∑ j, ‖T i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hMpos : 0 < M := by rw [hM]; linarith
  have hTle : ∀ i j, ‖T i j‖ ≤ M := fun i j => by
    have h1 : ‖T i j‖ ≤ ∑ j', ‖T i j'‖ :=
      Finset.single_le_sum (f := fun j' => ‖T i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', ‖T i j'‖ ≤ ∑ i', ∑ j', ‖T i' j'‖ :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖T i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hM]; linarith
  obtain ⟨π, hπ0, hπ1, hπε⟩ := exists_nonzero_norm_lt hnt (div_pos hε hMpos)
  set Λ : Matrix (Fin q) (Fin q) Ω := diagonal (fun l : Fin q => π ^ (l : ℕ)) with hΛ
  set Λ' : Matrix (Fin q) (Fin q) Ω := diagonal (fun l : Fin q => (π ^ (l : ℕ))⁻¹) with hΛ'
  have hΛΛ' : Λ * Λ' = 1 := by
    rw [hΛ, hΛ', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext l; exact mul_inv_cancel₀ (pow_ne_zero _ hπ0)
  have hΛinv : Λ⁻¹ = Λ' := Matrix.inv_eq_right_inv hΛΛ'
  have hΛdet : IsUnit Λ.det := Matrix.isUnit_det_of_right_inverse hΛΛ'
  have hconj : Λ * P * B * (Λ * P)⁻¹ = Λ * T * Λ' := by
    rw [Matrix.mul_inv_rev, hΛinv, hT]; simp only [Matrix.mul_assoc]
  refine ⟨Λ * P, by rw [Matrix.det_mul]; exact hΛdet.mul hP, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hconj, hΛ, hΛ', diagonal_pow_conj_apply π, hlow i j hij, MulZeroClass.mul_zero, MulZeroClass.zero_mul]
  · rw [hroot]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hconj, hΛ, hΛ', diagonal_pow_conj_apply π]
    have : π ^ (i : ℕ) * T i i * (π ^ (i : ℕ))⁻¹ = T i i := by
      field_simp
    rw [this]
  · intro i j hji
    rw [hconj, hΛ, hΛ', diagonal_pow_conj_apply π]
    have hji' : (j : ℕ) ≤ (i : ℕ) := le_of_lt hji
    have hne : (i : ℕ) - (j : ℕ) ≠ 0 := by have : (j : ℕ) < (i : ℕ) := hji; omega
    have hpow : π ^ (i : ℕ) = π ^ ((i : ℕ) - (j : ℕ)) * π ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hji']
    have hent : π ^ (i : ℕ) * T i j * (π ^ (j : ℕ))⁻¹ = π ^ ((i : ℕ) - (j : ℕ)) * T i j := by
      rw [hpow]; field_simp
    rw [hent, norm_mul, norm_pow]
    have h1 : ‖π‖ ^ ((i : ℕ) - (j : ℕ)) ≤ ‖π‖ := pow_le_of_le_one (norm_nonneg _) hπ1 hne
    have h2 : ‖π‖ * M < ε := by rwa [lt_div_iff₀ hMpos] at hπε
    calc ‖π‖ ^ ((i : ℕ) - (j : ℕ)) * ‖T i j‖ ≤ ‖π‖ * M :=
          mul_le_mul h1 (hTle i j) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ε := h2.le

end Small2

section Pow
variable {K' : Type u} [Field K']

theorem lowerTriangular_pow {q : ℕ} {A : Matrix (Fin q) (Fin q) K'} (hA : ∀ i j : Fin q, i < j → A i j = 0) :
    ∀ n : ℕ, (∀ i j : Fin q, i < j → (A ^ n) i j = 0) ∧ ∀ i, (A ^ n) i i = (A i i) ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne (ne_of_lt hij)]
    · rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : i < l
      · rw [ih1 i l hl, MulZeroClass.zero_mul]
      · rw [hA l j (lt_of_le_of_lt (not_lt.1 hl) hij), MulZeroClass.mul_zero]
    · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih2 i, pow_succ]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h | h
        · rw [hA l i h, MulZeroClass.mul_zero]
        · rw [ih1 i l h, MulZeroClass.zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h

theorem companion_pow_row_zero {q : ℕ} (β : Fin q → K') (h0 : 0 < q) :
    ∀ n : ℕ, n < q → ∀ j : Fin q, (Curves.Local.NormalModule.companion β ^ n) ⟨0, h0⟩ j = if (j : ℕ) = n then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro _ j
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : (j : ℕ) = 0
    · rw [if_pos (Fin.ext hj.symm), if_pos hj]
    · rw [if_neg (fun e => hj (congrArg Fin.val e).symm), if_neg hj]
  | succ n ih =>
    intro hn j
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨n, by omega⟩ : Fin q)]
    · rw [ih (by omega), if_pos rfl, _root_.one_mul]
      simp only [Curves.Local.NormalModule.companion]
      rw [if_pos hn]
    · intro l _ hl
      rw [ih (by omega), if_neg (fun e => hl (Fin.ext e)), MulZeroClass.zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem companion_pow_rank_row_zero {q : ℕ} (β : Fin q → K') (h0 : 0 < q) (j : Fin q) :
    (Curves.Local.NormalModule.companion β ^ q) ⟨0, h0⟩ j = -β j := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
  · rw [companion_pow_row_zero β h0 m (by omega), if_pos rfl, _root_.one_mul]
    simp only [Curves.Local.NormalModule.companion]
    rw [if_neg (lt_irrefl _)]
  · intro l _ hl
    rw [companion_pow_row_zero β h0 m (by omega), if_neg (fun e => hl (Fin.ext e)), MulZeroClass.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Pow

section UltraM
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem isIntegralMatrix_mul {q : ℕ} {X Y : Matrix (Fin q) (Fin q) Ω} (hX : IsIntegralMatrix X) (hY : IsIntegralMatrix Y) : IsIntegralMatrix (X * Y) :=
  entrywiseNormLE_isIntegralMatrix_mul zero_le_one hX hY

theorem isIntegralMatrix_pow {q : ℕ} {X : Matrix (Fin q) (Fin q) Ω} (hX : IsIntegralMatrix X) : ∀ n : ℕ, IsIntegralMatrix (X ^ n) := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact isIntegralMatrix_mul ih hX

theorem isSmallMatrix_pow_sub {q : ℕ} {X Y : Matrix (Fin q) (Fin q) Ω} (hX : IsIntegralMatrix X) (hY : IsIntegralMatrix Y)
    (h : IsSmallMatrix (X - Y)) : ∀ n : ℕ, IsSmallMatrix (X ^ n - Y ^ n) := by
  intro n
  induction n with
  | zero => intro i j; simp
  | succ n ih =>
    have e : X ^ (n + 1) - Y ^ (n + 1) = X ^ n * (X - Y) + (X ^ n - Y ^ n) * Y := by
      rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    exact entrywiseNormLT_add (entrywiseNormLT_isIntegralMatrix_mul one_pos (isIntegralMatrix_pow hX n) h) (entrywiseNormLT_mul_isIntegralMatrix one_pos ih hY)

theorem norm_sub_le_max_norm (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

end UltraM

theorem coe_add_lt_of_lt_sub {s r : ℝ} {x : EReal} (h : ((s : ℝ) : EReal) < x - ((r : ℝ) : EReal)) :
    ((r : ℝ) : EReal) + ((s : ℝ) : EReal) < x := by
  induction x using EReal.rec with
  | bot => simp at h
  | top => rw [← EReal.coe_add]; exact EReal.coe_lt_top _
  | coe y =>
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at h
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

theorem xpow_zero_eq_one {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    {F : MonomialFrame K} (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h00 := hF.valuePow_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h00
  have hne := hF.valuePow_ne_zero 0 (zero_mem _)
  have e : F.valuePow 0 * F.valuePow 0 = F.valuePow 0 * 1 := by rw [_root_.mul_one, ← h00]
  exact mul_left_cancel₀ hne e
end

open Splitting

section L9
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem entrywiseDeriv_scaledCompanionBasisIsBasis_add {K : IntermediateField k Ω} {F : MonomialFrame K} (hF : F.IsMonomialFrame) (D : Derivation k Ω Ω) {q : ℕ}
    (B : Matrix (Fin q) (Fin q) Ω) (v α : Fin q → Ω) {s₀ : ℝ} (hs : s₀ ∈ divisibleValueGroup K)
    (hcyc : IsCyclicVectorData D B v α) :
    entrywiseDeriv D (scaledCompanionBasis F D B v s₀) + scaledCompanionBasis F D B v s₀ * B = scaledCompanionMatrix F D α s₀ * scaledCompanionBasis F D B v s₀ := by
  have hcm : ∀ n : ℕ, -((n : ℝ) * s₀) ∈ divisibleValueGroup K := fun n => by
    have := intCast_mul_mem_divisibleValueGroup hs (-(n : ℤ)); push_cast at this; simpa [_root_.neg_mul] using this
  have hcne : ∀ n : ℕ, F.valuePow (-((n : ℝ) * s₀)) ≠ 0 := fun n => hF.valuePow_ne_zero _ (hcm n)
  ext i j
  have hL : (entrywiseDeriv D (scaledCompanionBasis F D B v s₀) + scaledCompanionBasis F D B v s₀ * B) i j =
      D (F.valuePow (-(((i : ℕ) : ℝ) * s₀))) * ((nablaVec D B)^[(i : ℕ)] v) j +
        F.valuePow (-(((i : ℕ) : ℝ) * s₀)) * ((nablaVec D B)^[(i : ℕ) + 1] v) j := by
    rw [Function.iterate_succ_apply']
    simp only [Matrix.add_apply, entrywiseDeriv, nablaVec, Pi.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      scaledCompanionBasis, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, _root_.mul_add, Finset.mul_sum]
    simp only [_root_.mul_assoc]
    ring
  rw [hL]
  have hd : scaledCompanionDiag F D s₀ (i : ℕ) * F.valuePow (-(((i : ℕ) : ℝ) * s₀)) = D (F.valuePow (-(((i : ℕ) : ℝ) * s₀))) :=
    div_mul_cancel₀ _ (hcne i)
  simp only [Matrix.mul_apply, scaledCompanionMatrix, _root_.add_mul, Finset.sum_add_distrib, ite_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have hPij : ∀ l : Fin q, scaledCompanionBasis F D B v s₀ l j =
      F.valuePow (-(((l : ℕ) : ℝ) * s₀)) * ((nablaVec D B)^[(l : ℕ)] v) j := fun l => rfl
  rw [hPij i, ← hd]
  by_cases h : (i : ℕ) + 1 < q
  · have hq : ¬ ((i : ℕ) + 1 = q) := by omega
    simp only [hq, if_false, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin q) (fun b _ hb => if_neg (fun e => hb (Fin.ext e)))
      (by simp), if_pos rfl, hPij]
    have hx : F.valuePow s₀ * F.valuePow (-((((i : ℕ) + 1 : ℕ) : ℝ) * s₀)) = F.valuePow (-(((i : ℕ) : ℝ) * s₀)) :=
      xpow_mul_xpow_of_add hF hs (hcm _) (by push_cast; ring)
    rw [← hx]
    ring
  · have hq : (i : ℕ) + 1 = q := by omega
    have h0 : ∀ x : Fin q, ¬ ((x : ℕ) = (i : ℕ) + 1) := fun x e => by omega
    rw [Finset.sum_eq_zero (fun x _ => if_neg (h0 x)), zero_add]
    simp only [hq, if_true]
    rw [hcyc.2]
    simp only [hPij, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hqi : ((i : ℕ) : ℝ) + 1 = q := by exact_mod_cast hq
    have hcq : ∀ l : ℕ, -(((q : ℝ) - 1 - (l : ℝ)) * s₀) ∈ divisibleValueGroup K := fun l => by
      have := intCast_mul_mem_divisibleValueGroup hs (-((q : ℤ) - 1 - (l : ℤ))); push_cast at this; rwa [_root_.neg_mul] at this
    have hx : ∀ l : Fin q, F.valuePow (-(((q : ℝ) - 1 - ((l : ℕ) : ℝ)) * s₀)) * F.valuePow (-(((l : ℕ) : ℝ) * s₀)) =
        F.valuePow (-(((i : ℕ) : ℝ) * s₀)) := fun l =>
      xpow_mul_xpow_of_add hF (hcq l) (hcm l) (by rw [← hqi]; ring)
    have hsum : ∑ l : Fin q, -(F.valuePow (-(((i : ℕ) : ℝ) * s₀)) * (α l * ((nablaVec D B)^[(l : ℕ)] v) j)) =
        ∑ l : Fin q, -(α l * F.valuePow (-(((q : ℝ) - 1 - ((l : ℕ) : ℝ)) * s₀))) *
          (F.valuePow (-(((l : ℕ) : ℝ) * s₀)) * ((nablaVec D B)^[(l : ℕ)] v) j) :=
      Finset.sum_congr rfl fun l _ => by rw [← hx l]; ring
    rw [_root_.mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, hsum]
    ring

theorem scaledCompanionBasisIsBasis_properties (K : IntermediateField k Ω) (F : MonomialFrame K) : ScaledCompanionBasisIsBasis K F := by
  intro hStd D q B v α s₀ hcyc hs
  have hF : F.IsMonomialFrame := hStd.2
  have hcm : ∀ n : ℕ, -((n : ℝ) * s₀) ∈ divisibleValueGroup K := fun n => by
    have := intCast_mul_mem_divisibleValueGroup hs (-(n : ℤ)); push_cast at this; simpa [_root_.neg_mul] using this
  have hcne : ∀ n : ℕ, F.valuePow (-((n : ℝ) * s₀)) ≠ 0 := fun n => hF.valuePow_ne_zero _ (hcm n)
  have hli : LinearIndependent Ω (fun i : Fin q => scaledCompanionBasis F D B v s₀ i) := by
    have := hcyc.1.units_smul (fun i : Fin q => Units.mk0 (F.valuePow (-(((i : ℕ) : ℝ) * s₀))) (hcne i))
    convert this using 1
    rfl
  have hdet : IsUnit (scaledCompanionBasis F D B v s₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli)
  have hg : Statement.gaugeTransform D B (scaledCompanionBasis F D B v s₀) = scaledCompanionMatrix F D α s₀ := by
    rw [Statement.gaugeTransform, entrywiseDeriv_scaledCompanionBasisIsBasis_add hF D B v α hs hcyc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have h3 : ∀ i : ℕ, derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) ≤ addVal (scaledCompanionDiag F D s₀ i) := by
    intro i
    have hmem : F.valuePow (-((i : ℝ) * s₀)) ∈ frameFieldAlgClosure F := (towerFieldsBasicFacts K F hStd).1 _ (hcm i)
    have hne : (⟨_, hmem⟩ : frameFieldAlgClosure F) ≠ 0 := fun e => hcne i (congrArg Subtype.val e)
    have h1 : derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) ≤
        addVal (D (F.valuePow (-((i : ℝ) * s₀)))) - addVal (F.valuePow (-((i : ℝ) * s₀))) :=
      iInf₂_le (⟨_, hmem⟩ : frameFieldAlgClosure F) hne
    show _ ≤ addVal (D (F.valuePow (-((i : ℝ) * s₀))) / F.valuePow (-((i : ℝ) * s₀)))
    rw [nu_div_eq_sub _ (hcne i)]
    exact h1
  have h4 : ((s₀ : ℝ) : EReal) ≤ cyclicSlope α → ∀ j : Fin q,
      ((s₀ : ℝ) : EReal) ≤ addVal (α j * F.valuePow (-(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀))) := by
    intro hsc j
    by_cases hα : α j = 0
    · rw [hα, MulZeroClass.zero_mul, nu_zero_eq_top]; exact le_top
    · have hcq : -(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀) ∈ divisibleValueGroup K := by
        have := intCast_mul_mem_divisibleValueGroup hs (-((q : ℤ) - 1 - ((j : ℕ) : ℤ))); push_cast at this; rwa [_root_.neg_mul] at this
      have h1 := hsc.trans (iInf_le _ j)
      rw [if_neg hα] at h1
      have h2 : s₀ ≤ addValReal (α j) / ((q : ℝ) - ((j : ℕ) : ℝ)) := EReal.coe_le_coe_iff.1 h1
      have hpos : 0 < (q : ℝ) - ((j : ℕ) : ℝ) := by
        have := j.isLt; rw [sub_pos]; exact_mod_cast this
      rw [le_div_iff₀ hpos] at h2
      rw [nu_eq_coe_addValReal (mul_ne_zero hα (hF.valuePow_ne_zero _ hcq)), addValReal_mul hα (hF.valuePow_ne_zero _ hcq), hF.addValReal_valuePow _ hcq]
      apply EReal.coe_le_coe_iff.2
      have : addValReal (α j) + -(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀) - s₀ =
          addValReal (α j) - s₀ * ((q : ℝ) - ((j : ℕ) : ℝ)) := by ring
      linarith
  refine ⟨hdet, hg, h3, h4, fun hsc hphi => ?_⟩
  rw [hg, entriesValueGe_iff_entrywiseNormLE]
  intro i j
  have hxs : ‖F.valuePow s₀‖ ≤ Real.exp (-s₀) := (norm_xpow_eq_exp hF hs).le
  have hε : 0 ≤ Real.exp (-s₀) := (Real.exp_pos _).le
  have hl : ‖-(α j * F.valuePow (-(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀)))‖ ≤ Real.exp (-s₀) := by
    rw [norm_neg, ← le_nu_iff]; exact h4 hsc j
  have hdi : ‖scaledCompanionDiag F D s₀ (i : ℕ)‖ ≤ Real.exp (-s₀) := by rw [← le_nu_iff]; exact hphi.trans (h3 _)
  simp only [scaledCompanionMatrix]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _)
    (max_le (le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)) ?_)
  · split_ifs
    · exact hxs
    · rw [norm_zero]; exact hε
  · split_ifs
    · exact hl
    · rw [norm_zero]; exact hε
  · split_ifs with hij
    · subst hij; exact hdi
    · rw [norm_zero]; exact hε

theorem gauge_zero_derivation {q : ℕ} (B P : Matrix (Fin q) (Fin q) Ω) :
    Statement.gaugeTransform (0 : Derivation k Ω Ω) B P = P * B * P⁻¹ := by
  have h0 : entrywiseDeriv (0 : Derivation k Ω Ω) P = 0 := by ext i j; simp [entrywiseDeriv]
  rw [Statement.gaugeTransform, h0, zero_add]

theorem exists_basis_entriesValueGe_minEigenvalueVal (K : IntermediateField k Ω) (F : MonomialFrame K) : LinearConnBasisOfEigenvalueBound K F := by
  intro hStd q B s₀ _ hsE
  have : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
  have hnt : ∃ a : Ω, a ≠ 0 ∧ ‖a‖ ≠ 1 := by
    obtain ⟨a, -, h⟩ := hStd.1.2.2.exists_norm_ne_one; exact ⟨a, h⟩
  obtain ⟨P, hP, hlow, hroot, hsmall⟩ := exists_lowerTriangular_conj_small hnt B (Real.exp_pos (-s₀))
  refine ⟨P, hP, ?_⟩
  rw [gauge_zero_derivation, entriesValueGe_iff_entrywiseNormLE]
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · rw [hlow i j h, norm_zero]; exact (Real.exp_pos _).le
  · subst h; rw [← le_nu_iff]
    exact hsE.trans (iInf₂_le _ (by rw [hroot]; exact isRoot_prod_X_sub_C _ i))
  · exact hsmall i j h

theorem scaledCompanionBasisIsBasis_integral_of_isAdmissibleLevel (K : IntermediateField k Ω) (F : MonomialFrame K) : IntegralNonNilpotentAtLevel K F := by
  intro hStd D q B s hSL
  obtain ⟨hD, hsG, hlev⟩ := hSL
  have hF : F.IsMonomialFrame := hStd.2
  have hphi : derivationOrder D ≤ derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) := by
    unfold derivationOrderOn
    refine le_iInf₂ fun h hh => ?_
    have hh' : (h : Ω) ≠ 0 := fun e => hh (Subtype.ext (by simpa using e))
    exact iInf₂_le (h : Ω) hh'
  have hi : ((s : ℝ) : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) := by
    rcases hlev with h | ⟨h1, h2⟩
    · exact lt_of_lt_of_le h hphi
    · rw [h1]; exact h2
  have hii : ∀ h : Ω, h ≠ 0 → addVal h + ((s : ℝ) : EReal) < addVal (D h) := by
    intro h hh
    rcases hlev with hlt | ⟨h1, h2⟩
    · have h3 : derivationOrder D ≤ addVal (D h) - addVal h := iInf₂_le h hh
      have h4 := lt_of_lt_of_le hlt h3
      rw [nu_eq_coe_addValReal hh] at h4 ⊢
      exact coe_add_lt_of_lt_sub h4
    · have := strictValuationGrowth K F hStd D hD h2 h hh
      rw [← h1, add_comm] at this; exact this
  have hmsG : -s ∈ divisibleValueGroup K := neg_mem hsG
  have hxn : ‖F.valuePow (-s)‖ = Real.exp s := by rw [norm_xpow_eq_exp hF hmsG, neg_neg]
  have hes : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hintOf : ∀ {G : Matrix (Fin q) (Fin q) Ω}, (∀ i j, ‖G i j‖ ≤ Real.exp (-s)) → IsIntegralMatrix (F.valuePow (-s) • G) := by
    intro G hG i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hxn, ← hes]
    exact mul_le_mul_of_nonneg_left (hG i j) (Real.exp_pos _).le
  refine ⟨hi, hii, fun v α hcyc hsc => ?_, fun hD0 hsE => ?_⟩
  · classical
    obtain ⟨hdet, hg, h3, -, h5⟩ := scaledCompanionBasisIsBasis_properties K F hStd D q B v α s hcyc hsG
    have hMge := h5 hsc.ge hi.le
    have hint : IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s)) := hintOf ((entriesValueGe_iff_entrywiseNormLE _ _).1 hMge)
    have hcq : ∀ l : ℕ, -(((q : ℝ) - 1 - (l : ℝ)) * s) ∈ divisibleValueGroup K := fun l => by
      have := intCast_mul_mem_divisibleValueGroup hsG (-((q : ℤ) - 1 - (l : ℤ))); push_cast at this; rwa [_root_.neg_mul] at this
    have hx1 : F.valuePow (-s) * F.valuePow s = 1 := by
      rw [xpow_mul_xpow_of_add hF hmsG hsG (neg_add_cancel s), xpow_zero_eq_one hF]
    have hdiff : ∀ i j, (F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s) -
        Curves.Local.NormalModule.companion (fun j : Fin q => α j * F.valuePow (-(((q : ℝ) - ((j : ℕ) : ℝ)) * s)))) i j =
        if i = j then F.valuePow (-s) * scaledCompanionDiag F D s (i : ℕ) else 0 := by
      intro i j
      rw [hg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [scaledCompanionMatrix, Curves.Local.NormalModule.companion]
      by_cases h : (i : ℕ) + 1 < q
      · have hq : ¬ ((i : ℕ) + 1 = q) := by omega
        rw [if_pos h, if_neg hq]
        by_cases hj : (j : ℕ) = (i : ℕ) + 1
        · have hij : i ≠ j := fun e => by rw [e] at hj; omega
          rw [if_pos hj, if_pos hj, if_neg hij, if_neg hij, add_zero, add_zero, hx1, sub_self]
        · rw [if_neg hj, if_neg hj]
          split_ifs <;> ring
      · have hq : (i : ℕ) + 1 = q := by omega
        have hj : ¬ ((j : ℕ) = (i : ℕ) + 1) := by have := j.isLt; omega
        rw [if_neg h, if_pos hq, if_neg hj]
        have hx2 : F.valuePow (-s) * F.valuePow (-(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s)) =
            F.valuePow (-(((q : ℝ) - ((j : ℕ) : ℝ)) * s)) := xpow_mul_xpow_of_add hF hmsG (hcq j) (by ring)
        split_ifs <;> linear_combination (-(α j)) * hx2
    have hsmall : IsSmallMatrix (F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s) -
        Curves.Local.NormalModule.companion (fun j : Fin q => α j * F.valuePow (-(((q : ℝ) - ((j : ℕ) : ℝ)) * s)))) := by
      intro i j
      rw [hdiff]
      split_ifs
      · rw [norm_mul, hxn, ← hes]
        refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
        rw [← lt_nu_iff]; exact lt_of_lt_of_le hi (h3 _)
      · rw [norm_zero]; exact one_pos
    refine ⟨hdet, hint, hsmall, ?_⟩

    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; exfalso; unfold cyclicSlope at hsc; rw [iInf_of_empty] at hsc; exact EReal.top_ne_coe s hsc
      · exact h0
    have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
    set β : Fin q → Ω := fun j => α j * F.valuePow (-(((q : ℝ) - ((j : ℕ) : ℝ)) * s)) with hβ
    set A := F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s) with hA
    set C := Curves.Local.NormalModule.companion β with hC
    have hCint : IsIntegralMatrix C := fun i j => by
      have e : C i j = A i j - (A - C) i j := by rw [Matrix.sub_apply, sub_sub_cancel]
      rw [e]
      exact le_trans (norm_sub_le_max_norm _ _) (max_le (hint i j) (hsmall i j).le)
    have hpow := isSmallMatrix_pow_sub hint hCint hsmall q
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin q =>
      if α j = 0 then (⊤ : EReal) else ((addValReal (α j) / ((q : ℝ) - (j : ℕ)) : ℝ) : EReal))
    have hj₀' := hj₀.trans hsc
    have hα : α j₀ ≠ 0 := by
      intro h0; simp only [h0, if_true] at hj₀'; exact EReal.top_ne_coe s hj₀'
    simp only [hα, if_false, EReal.coe_eq_coe_iff] at hj₀'
    have hpos : 0 < (q : ℝ) - ((j₀ : ℕ) : ℝ) := by
      have := j₀.isLt; rw [sub_pos]; exact_mod_cast this
    have hvα : addValReal (α j₀) = s * ((q : ℝ) - ((j₀ : ℕ) : ℝ)) := by
      rw [div_eq_iff hpos.ne'] at hj₀'; exact hj₀'
    have hqj : -(((q : ℝ) - ((j₀ : ℕ) : ℝ)) * s) ∈ divisibleValueGroup K := by
      have := intCast_mul_mem_divisibleValueGroup hsG (-((q : ℤ) - ((j₀ : ℕ) : ℤ))); push_cast at this; rwa [_root_.neg_mul] at this
    have hβ1 : ‖β j₀‖ = 1 := by
      have hxne := hF.valuePow_ne_zero _ hqj
      have hv : addValReal (β j₀) = 0 := by
        simp only [hβ]; rw [addValReal_mul hα hxne, hF.addValReal_valuePow _ hqj, hvα]; ring
      simp only [addValReal, neg_eq_zero] at hv
      exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (mul_ne_zero hα hxne)) hv
    intro hAq
    have hCq : IsSmallMatrix (C ^ q) := fun i j => by
      have e : (C ^ q) i j = (A ^ q) i j - (A ^ q - C ^ q) i j := by rw [Matrix.sub_apply, sub_sub_cancel]
      rw [e]
      exact lt_of_le_of_lt (norm_sub_le_max_norm _ _) (max_lt (hAq i j) (hpow i j))
    have := hCq ⟨0, hq0⟩ j₀
    rw [hC, companion_pow_rank_row_zero β hq0 j₀, norm_neg, hβ1] at this
    exact lt_irrefl _ this
  · subst hD0
    have : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
    have hnt : ∃ a : Ω, a ≠ 0 ∧ ‖a‖ ≠ 1 := by
      obtain ⟨a, -, h⟩ := hStd.1.2.2.exists_norm_ne_one; exact ⟨a, h⟩
    obtain ⟨P, hP, hlow, hcp, hsm⟩ := exists_lowerTriangular_conj_small hnt B (Real.exp_pos (-s))
    set T := P * B * P⁻¹ with hT
    have hroot : ∀ i, B.charpoly.IsRoot (T i i) := fun i => by rw [hcp]; exact isRoot_prod_X_sub_C _ i
    have hdiag : ∀ i, ‖T i i‖ ≤ Real.exp (-s) := fun i => by
      rw [← le_nu_iff]; exact hsE.ge.trans (iInf₂_le _ (hroot i))
    have hTle : ∀ i j, ‖T i j‖ ≤ Real.exp (-s) := fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · rw [hlow i j h, norm_zero]; exact (Real.exp_pos _).le
      · subst h; exact hdiag i
      · exact hsm i j h
    refine ⟨P, hP, ?_, ?_⟩
    · rw [gauge_zero_derivation]; exact hintOf hTle
    · rw [gauge_zero_derivation]

      have hsEig : minEigenvalueVal B = ⨅ i : Fin q, addVal (T i i) := by
        apply le_antisymm
        · exact le_iInf fun i => iInf₂_le _ (hroot i)
        · refine le_iInf₂ fun μ hμ => ?_
          rw [hcp] at hμ
          obtain ⟨i, rfl⟩ := eq_of_isRoot_prod_X_sub_C _ hμ
          exact iInf_le _ i
      rw [hsEig] at hsE
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; exfalso; rw [iInf_of_empty] at hsE; exact EReal.top_ne_coe s hsE
        · exact h0
      have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin q => addVal (T i i))
      have hnu : addVal (T i₀ i₀) = ((s : ℝ) : EReal) := hi₀.trans hsE
      have hT0 : T i₀ i₀ ≠ 0 := by intro h0; rw [h0, nu_zero_eq_top] at hnu; exact EReal.top_ne_coe s hnu
      have hnT : ‖T i₀ i₀‖ = Real.exp (-s) := by
        rw [nu_eq_coe_addValReal hT0, EReal.coe_eq_coe_iff] at hnu
        simp only [addValReal] at hnu
        rw [← Real.exp_log (norm_pos_iff.2 hT0)]; congr 1; linarith
      have hAlow : ∀ i j : Fin q, i < j → (F.valuePow (-s) • T) i j = 0 := fun i j h => by
        rw [Matrix.smul_apply, hlow i j h, smul_zero]
      intro hsm2
      have h1 := hsm2 i₀ i₀
      rw [(lowerTriangular_pow hAlow q).2 i₀, Matrix.smul_apply, smul_eq_mul, norm_pow, norm_mul, hxn, hnT, hes,
        one_pow] at h1
      exact lt_irrefl _ h1

end L9

end Foliation.AllRanks.Local.Splitting

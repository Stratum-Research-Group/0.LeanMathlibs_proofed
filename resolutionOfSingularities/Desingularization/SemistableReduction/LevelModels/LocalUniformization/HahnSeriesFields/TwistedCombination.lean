import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveParametrization
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TwistedCombination

variable {κ : Type*} [Field κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

lemma coeff_additivePolyComp_monomial (j : ℕ) (c : κ) (b : κ[X]) (k : ℕ) :
    (additivePolyComp p (monomial j c) b).coeff (k + j) = c * b.coeff k ^ p ^ j := by
  rw [additivePolyComp, sum_monomial_index _ _ (by simp), mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_map,
    iterateFrobenius_def]

lemma coeff_additivePolyComp_monomial_of_lt (j : ℕ) (c : κ) (b : κ[X]) {k : ℕ} (h : k < j) :
    (additivePolyComp p (monomial j c) b).coeff k = 0 := by
  rw [additivePolyComp, sum_monomial_index _ _ (by simp), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    if_neg h.not_ge, mul_zero]

def DegreesLT {ι : Type*} (d : ℕ) (χ : ι → κ[X]) : Prop := ∀ i k, d ≤ k → (χ i).coeff k = 0

noncomputable def twistedCombination {ι σ : Type*} [Fintype σ] (ψ : σ → ι → κ[X]) (D : σ → ℕ) (c : σ → κ)
    (d : ℕ) : ι → κ[X] := ∑ l, fun i => additivePolyComp p (monomial (d - D l) (c l ^ p ^ d)) (ψ l i)

section
variable {ι σ : Type*} [Fintype σ] {ψ : σ → ι → κ[X]} {D : σ → ℕ} {c : σ → κ} {d : ℕ}

lemma twistedCombination_coeff (hc : ∀ l, d < D l → c l = 0) (i : ι) (k : ℕ) :
    (twistedCombination p ψ D c d i).coeff (d + k) =
      ∑ l, c l ^ p ^ d * (ψ l i).coeff (D l + k) ^ p ^ (d - D l) := by
  rw [twistedCombination, Finset.sum_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : d < D l
  · simp [hc l h, hp.out.ne_zero, additivePolyComp]
  · rw [← coeff_additivePolyComp_monomial]; congr 1; omega

lemma degreesLT_twistedCombination (hc : ∀ l, d < D l → c l = 0) (hD : ∀ l i, (ψ l i).natDegree ≤ D l) :
    DegreesLT (d + 1) (twistedCombination p ψ D c d) := fun i k hk => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_assoc, twistedCombination_coeff p hc]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by have := hD l i; omega)]
  simp [hp.out.ne_zero]

lemma coeff_twistedCombination_eq_pow (hc : ∀ l, d < D l → c l = 0) (i : ι) {a : σ → κ}
    (ha : ∀ l, (ψ l i).coeff (D l) = a l ^ p ^ D l) :
    (twistedCombination p ψ D c d i).coeff d = (∑ l, c l * a l) ^ p ^ d := by
  have := twistedCombination_coeff p (ψ := ψ) hc i 0
  rw [add_zero] at this
  rw [this, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : d < D l
  · simp [hc l h, hp.out.ne_zero]
  · rw [add_zero, ha, ← pow_mul, ← pow_add, mul_pow]; congr 3; omega

lemma evalCharacter_twistedCombination [Fintype ι] {z : ι → κ} (h : ∀ l, evalCharacter p (ψ l) z = 0) :
    evalCharacter p (twistedCombination p ψ D c d) z = 0 :=
  (annihilatorCharacters p {z}).sum_mem (fun l _ => by
    rintro _ rfl
    rw [evalCharacter_additivePolyComp, h, evalAdditive_zero_right]) z rfl
end

variable [IsAlgClosed κ] {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma exists_eq_pow_pow (d : ℕ) (x : κ) : ∃ y, x = y ^ p ^ d :=
  (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos d)).imp fun _ h => h.symm

def HasInvertibleLeadingMatrix (P : (σ ⊕ σ → κ[X]) → Prop) (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ) (a : Matrix σ σ κ) : Prop :=
  (∀ l, P (ψ l)) ∧ a.det ≠ 0 ∧ (∀ l i, (ψ l i).natDegree ≤ D l) ∧
    ∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l

omit [IsAlgClosed κ] in
lemma natDegree_le_of_degreesLT {ι : Type*} {d : ℕ} {χ : ι → κ[X]} (h : DegreesLT (d + 1) χ) (i : ι) :
    (χ i).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.2 fun k hk => h i k hk

lemma exists_coeff_eq_pow_of_degree_sum_minimal {P : (σ ⊕ σ → κ[X]) → Prop} {ψ : σ → σ ⊕ σ → κ[X]} {D : σ → ℕ} {a : Matrix σ σ κ}
    (h : HasInvertibleLeadingMatrix p P ψ D a) (hm : ∀ ψ' D' a', HasInvertibleLeadingMatrix p P ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l)
    {χ : σ ⊕ σ → κ[X]} (hχ : P χ) {d : ℕ} (hd : DegreesLT (d + 1) χ) :
    ∃ c : σ → κ, (∀ l, d < D l → c l = 0) ∧
      ∀ i, (χ (Sum.inl i)).coeff d = (∑ l, c l * a l i) ^ p ^ d := by
  choose w hw using fun i => exists_eq_pow_pow p d ((χ (Sum.inl i)).coeff d)
  obtain ⟨c, hc⟩ : ∃ c, Matrix.vecMul c a = w :=
    Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.2.1.isUnit) w
  have hc' : w = ∑ l, c l • a l := by
    ext i; simp [← hc, Matrix.vecMul, dotProduct]
  refine ⟨c, fun l hl => ?_, fun i => by rw [hw, hc']; simp⟩
  by_contra c0
  have := hm (Function.update ψ l χ) (Function.update D l d) (a.updateRow l w) ⟨fun m => ?_, ?_,
    fun m i => ?_, fun m i => ?_⟩
  · refine this.not_gt (Finset.sum_lt_sum (fun m _ => ?_) ⟨l, Finset.mem_univ _, by simpa⟩)
    by_cases e : m = l
    · subst e; simpa using hl.le
    · simp [e]
  · by_cases e : m = l
    · subst e; simpa
    · simpa [e] using h.1 m
  · rw [hc', Matrix.det_updateRow_sum]; exact mul_ne_zero c0 h.2.1
  · by_cases e : m = l
    · subst e; simpa using natDegree_le_of_degreesLT hd i
    · simpa [e] using h.2.2.1 m i
  · by_cases e : m = l
    · subst e; simpa using hw i
    · simpa [e, Matrix.updateRow_ne e] using h.2.2.2 m i

lemma degreesLT_of_coeff_eq_zero {ι : Type*} {d : ℕ} {χ : ι → κ[X]} (h : DegreesLT (d + 1) χ) (h' : ∀ i, (χ i).coeff d = 0) :
    DegreesLT d χ := fun i k hk => hk.eq_or_lt.elim (fun e => e ▸ h' i) (h i k)

theorem exists_annihilator_basis_isUnit_leadingCoeff (Z : Set (σ ⊕ σ → κ)) (Q : (σ ⊕ σ → κ[X]) → Prop)
    (h1 : ∀ χ ∈ annihilatorCharacters p Z, ∀ d, DegreesLT d (fun i => χ (Sum.inl i)) ↔ DegreesLT d fun i => χ (Sum.inr i))
    (h2 : ∀ χ ∈ annihilatorCharacters p Z, ∀ d, DegreesLT d χ →
      χ ∈ Submodule.span κ {φ | (φ ∈ annihilatorCharacters p Z ∧ Q φ) ∧ DegreesLT d φ})
    (h3 : ∀ i, ∃ χ ∈ annihilatorCharacters p Z, Q χ ∧ χ (Sum.inl i) ≠ 0 ∧ ∀ j, j ≠ i → χ (Sum.inl j) = 0) :
    ∃ (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ) (a b : Matrix σ σ κ),
      (∀ l, ψ l ∈ annihilatorCharacters p Z ∧ Q (ψ l)) ∧ IsUnit a ∧ IsUnit b ∧ (∀ l i, (ψ l i).natDegree ≤ D l) ∧
      (∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l ∧
        (ψ l (Sum.inr i)).coeff (D l) = b l i ^ p ^ D l) ∧
      ∀ z, (∀ l, evalCharacter p (ψ l) z = 0) → ∀ χ ∈ annihilatorCharacters p Z, evalCharacter p χ z = 0 := by
  classical
  have ex : ∃ n, ∃ ψ D a, HasInvertibleLeadingMatrix p (fun φ => φ ∈ annihilatorCharacters p Z ∧ Q φ) ψ D a ∧ ∑ l, D l = n := by
    choose χ hN hQ h0 hz using h3
    choose w hw using fun i => exists_eq_pow_pow p (χ i (Sum.inl i)).natDegree (χ i (Sum.inl i)).leadingCoeff
    refine ⟨_, χ, fun i => (χ i (Sum.inl i)).natDegree, Matrix.diagonal w,
      ⟨fun l => ⟨hN l, hQ l⟩, ?_, fun l => ?_, fun l i => ?_⟩, rfl⟩
    · rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ e => h0 i (leadingCoeff_eq_zero.1 ?_)
      rw [hw, e]; simp [hp.out.ne_zero]
    · have e : DegreesLT ((χ l (Sum.inl l)).natDegree + 1) fun i => χ l (Sum.inl i) := fun i k hk => by
        by_cases e : i = l
        · subst e; exact coeff_eq_zero_of_natDegree_lt hk
        · simp [hz l i e]
      rintro (i | i)
      · exact natDegree_le_of_degreesLT e i
      · exact natDegree_le_of_degreesLT ((h1 _ (hN l) _).1 e) i
    · by_cases e : i = l
      · subst e; simpa using hw i
      · simp [hz l i e, Matrix.diagonal_apply_ne' _ e, hp.out.ne_zero]
  obtain ⟨ψ, D, a, h, hn⟩ := Nat.find_spec ex
  have hm : ∀ ψ' D' a', HasInvertibleLeadingMatrix p (fun φ => φ ∈ annihilatorCharacters p Z ∧ Q φ) ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l :=
    fun ψ' D' a' h' => hn ▸ Nat.find_min' ex ⟨ψ', D', a', h', rfl⟩
  have hc : ∀ c d, twistedCombination p ψ D c d ∈ annihilatorCharacters p Z := fun c d z hz => evalCharacter_twistedCombination p fun l => (h.1 l).1 z hz
  choose b hb using fun l i => exists_eq_pow_pow p (D l) ((ψ l (Sum.inr i)).coeff (D l))
  have ua := (Matrix.isUnit_iff_isUnit_det _).2 h.2.1.isUnit
  refine ⟨ψ, D, a, Matrix.of b, h.1, ua, ?_, h.2.2.1, fun l i => ⟨h.2.2.2 l i, hb l i⟩, ?_⟩
  · refine Matrix.vecMul_injective_iff_isUnit.1 ?_
    refine (injective_iff_map_eq_zero (Matrix.vecMulLinear (Matrix.of b))).2 fun c h0 => ?_
    have hd : ∀ l, Finset.univ.sup D < D l → c l = 0 := fun l hl =>
      (hl.not_ge (Finset.le_sup (f := D) (Finset.mem_univ l))).elim
    have l1 := degreesLT_twistedCombination p hd h.2.2.1
    have l2 := (h1 _ (hc c _) _).2 (degreesLT_of_coeff_eq_zero (fun i => l1 (Sum.inr i)) fun i => by
      rw [coeff_twistedCombination_eq_pow p hd _ fun l => hb l i]
      have := congrFun h0 i
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply] at this
      rw [this]; simp [hp.out.ne_zero])
    refine Matrix.vecMul_injective_iff_isUnit.2 ua (funext fun i => ?_)
    have := l2 i _ le_rfl
    rw [coeff_twistedCombination_eq_pow p hd _ fun l => h.2.2.2 l i] at this
    simpa [Matrix.vecMul, dotProduct] using pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 this
  · intro z hz
    have key : ∀ d, ∀ χ ∈ annihilatorCharacters p Z, DegreesLT d χ → χ ∈ annihilatorCharacters p {z} := by
      intro d
      induction d with
      | zero =>
        intro χ _ h0
        have : χ = 0 := funext fun i => Polynomial.ext fun k => h0 i k (Nat.zero_le _)
        rw [this]; exact zero_mem _
      | succ d ih =>
        intro χ hχ hd
        refine Submodule.span_le.2 ?_ (h2 χ hχ _ hd)
        rintro φ ⟨hφ, hd⟩
        obtain ⟨c, c0, hc'⟩ := exists_coeff_eq_pow_of_degree_sum_minimal p h hm hφ hd
        have l1 : DegreesLT (d + 1) (φ - twistedCombination p ψ D c d) := fun i k hk => by
          simp [hd i k hk, degreesLT_twistedCombination p c0 h.2.2.1 i k hk]
        have m := sub_mem hφ.1 (hc c d)
        have l2 : DegreesLT d fun i => (φ - twistedCombination p ψ D c d) (Sum.inl i) :=
          degreesLT_of_coeff_eq_zero (fun i => l1 (Sum.inl i)) fun i => by
            simp [hc', coeff_twistedCombination_eq_pow p c0 _ fun l => h.2.2.2 l i]
        have := ih _ m (by
          rintro (i | i)
          · exact l2 i
          · exact (h1 _ m _).1 l2 i)
        have m2 : twistedCombination p ψ D c d ∈ annihilatorCharacters p {z} := by rintro _ rfl; exact evalCharacter_twistedCombination p hz
        simpa using add_mem this m2
    intro χ hχ
    refine key (Finset.univ.sup (fun i => (χ i).natDegree) + 1) χ hχ (fun i k hk => ?_) z rfl
    exact coeff_eq_zero_of_natDegree_lt
      ((Finset.le_sup (f := fun i => (χ i).natDegree) (Finset.mem_univ i)).trans_lt hk)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TwistedCombination

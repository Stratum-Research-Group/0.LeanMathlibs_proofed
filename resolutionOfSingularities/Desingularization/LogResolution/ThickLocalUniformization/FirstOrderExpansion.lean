import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {σ : Type} {m : ℕ}

theorem norm_add_le_of_norm_le {x y : Ω} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

theorem norm_mul_le_mul_of_norm_le {x y : Ω} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) : ‖x * y‖ ≤ r * s := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

def CoeffNormLe (c : ℝ) (P : MvPolynomial σ Ω) : Prop := ∀ d, ‖coeff d P‖ ≤ c

theorem CoeffNormLe.nonneg {c : ℝ} {P : MvPolynomial σ Ω} (h : CoeffNormLe c P) : 0 ≤ c := (norm_nonneg _).trans (h 0)

theorem CoeffNormLe.mono {c c' : ℝ} {P : MvPolynomial σ Ω} (h : CoeffNormLe c P) (hc : c ≤ c') : CoeffNormLe c' P :=
  fun d => (h d).trans hc

theorem coeffNormLe_C {c : ℝ} {x : Ω} (h : ‖x‖ ≤ c) : CoeffNormLe c (C x : MvPolynomial σ Ω) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact h
  · rw [norm_zero]; exact (norm_nonneg _).trans h

theorem coeffNormLe_zero {c : ℝ} (h : 0 ≤ c) : CoeffNormLe c (0 : MvPolynomial σ Ω) := fun d => by simpa using h

theorem coeffNormLe_X (i : σ) : CoeffNormLe 1 (X i : MvPolynomial σ Ω) := fun d => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem CoeffNormLe.add {c : ℝ} {P Q : MvPolynomial σ Ω} (h : CoeffNormLe c P) (h' : CoeffNormLe c Q) : CoeffNormLe c (P + Q) := fun d => by
  rw [MvPolynomial.coeff_add_apply]; exact norm_add_le_of_norm_le (h d) (h' d)

theorem CoeffNormLe.neg {c : ℝ} {P : MvPolynomial σ Ω} (h : CoeffNormLe c P) : CoeffNormLe c (-P) := fun d => by
  rw [MvPolynomial.coeff_neg, norm_neg]; exact h d

theorem CoeffNormLe.mul {c c' : ℝ} {P Q : MvPolynomial σ Ω} (h : CoeffNormLe c P) (h' : CoeffNormLe c' Q) :
    CoeffNormLe (c * c') (P * Q) := fun d => by
  classical
  rw [coeff_mul]; exact norm_sum_le_of_forall_norm_le _ _ (mul_nonneg h.nonneg h'.nonneg) fun x _ => norm_mul_le_mul_of_norm_le (h _) (h' _)

theorem coeffNormLe_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ Ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, CoeffNormLe c (f i)) : CoeffNormLe c (∑ i ∈ s, f i) := fun d => by
  rw [coeff_sum]; exact norm_sum_le_of_forall_norm_le _ _ hc fun i hi => h i hi d

theorem CoeffNormLe.pow {c : ℝ} {P : MvPolynomial σ Ω} (h : CoeffNormLe c P) (k : ℕ) : CoeffNormLe (c ^ k) (P ^ k) := by
  induction k with
  | zero => simpa using (coeffNormLe_C (σ := σ) (x := (1 : Ω)) (c := 1) (by simp))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable (lam : Ω) (W : Fin m → MvPolynomial σ Ω)

noncomputable def linearForm (ℓ : Fin m → Ω) : MvPolynomial σ Ω := ∑ a, C (ℓ a) * W a

def IsFirstOrderExpansion (c : ℝ) (T : MvPolynomial σ Ω) (v : Ω) (ℓ : Fin m → Ω) : Prop :=
  ‖v‖ ≤ c ∧ (∀ a, ‖ℓ a‖ ≤ c) ∧ CoeffNormLe (c * ‖lam‖ ^ 2) (T - C v - C lam * linearForm W ℓ)

def IsCloseWithin (c η : ℝ) (T T' : MvPolynomial σ Ω) : Prop := CoeffNormLe c T ∧ CoeffNormLe c T' ∧ CoeffNormLe (c * η) (T' - T)

variable {lam W}

theorem coeffNormLe_linearForm (hW : ∀ a, CoeffNormLe 1 (W a)) {c : ℝ} (hc : 0 ≤ c) {ℓ : Fin m → Ω} (h : ∀ a, ‖ℓ a‖ ≤ c) :
    CoeffNormLe c (linearForm W ℓ) :=
  coeffNormLe_sum _ _ hc fun a _ => by simpa using (coeffNormLe_C (h a)).mul (hW a)

theorem IsFirstOrderExpansion.mono {c c' : ℝ} {T : MvPolynomial σ Ω} {v : Ω} {ℓ : Fin m → Ω} (h : IsFirstOrderExpansion lam W c T v ℓ)
    (hc : c ≤ c') : IsFirstOrderExpansion lam W c' T v ℓ :=
  ⟨h.1.trans hc, fun a => (h.2.1 a).trans hc,
    h.2.2.mono (mul_le_mul_of_nonneg_right hc (by positivity))⟩

theorem IsFirstOrderExpansion.coeffNormLe_sub_C (hl : ‖lam‖ ≤ 1) (hW : ∀ a, CoeffNormLe 1 (W a)) {c : ℝ} {T : MvPolynomial σ Ω} {v : Ω}
    {ℓ : Fin m → Ω} (h : IsFirstOrderExpansion lam W c T v ℓ) : CoeffNormLe (c * ‖lam‖) (T - C v) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h.1
  have e : T - C v = (T - C v - C lam * linearForm W ℓ) + C lam * linearForm W ℓ := by ring
  rw [e]
  refine (h.2.2.mono (mul_le_mul_of_nonneg_left ?_ hc)).add ?_
  · nlinarith [norm_nonneg lam]
  · rw [mul_comm c]; exact (coeffNormLe_C le_rfl).mul (coeffNormLe_linearForm hW hc h.2.1)

theorem IsFirstOrderExpansion.coeffNormLe (hl : ‖lam‖ ≤ 1) (hW : ∀ a, CoeffNormLe 1 (W a)) {c : ℝ} {T : MvPolynomial σ Ω} {v : Ω}
    {ℓ : Fin m → Ω} (h : IsFirstOrderExpansion lam W c T v ℓ) : CoeffNormLe c T := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h.1
  have e : T = (T - C v) + C v := by ring
  rw [e]
  exact ((h.coeffNormLe_sub_C hl hW).mono (mul_le_of_le_one_right hc hl)).add (coeffNormLe_C h.1)

theorem isFirstOrderExpansion_C {c : ℝ} {x : Ω} (h : ‖x‖ ≤ c) : IsFirstOrderExpansion lam W c (C x) x 0 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  refine ⟨h, fun a => by simpa using hc, ?_⟩
  have : (C x : MvPolynomial σ Ω) - C x - C lam * linearForm W 0 = 0 := by simp [linearForm]
  rw [this]; exact coeffNormLe_zero (by positivity)

theorem IsFirstOrderExpansion.add {c : ℝ} {T T' : MvPolynomial σ Ω} {v v' : Ω} {ℓ ℓ' : Fin m → Ω}
    (h : IsFirstOrderExpansion lam W c T v ℓ) (h' : IsFirstOrderExpansion lam W c T' v' ℓ') :
    IsFirstOrderExpansion lam W c (T + T') (v + v') (ℓ + ℓ') := by
  refine ⟨norm_add_le_of_norm_le h.1 h'.1, fun a => norm_add_le_of_norm_le (h.2.1 a) (h'.2.1 a), ?_⟩
  have e : T + T' - C (v + v') - C lam * linearForm W (ℓ + ℓ') =
      (T - C v - C lam * linearForm W ℓ) + (T' - C v' - C lam * linearForm W ℓ') := by
    simp only [linearForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact h.2.2.add h'.2.2

theorem IsFirstOrderExpansion.mul (hl : ‖lam‖ ≤ 1) (hW : ∀ a, CoeffNormLe 1 (W a)) {c c' : ℝ} {T T' : MvPolynomial σ Ω}
    {v v' : Ω} {ℓ ℓ' : Fin m → Ω} (h : IsFirstOrderExpansion lam W c T v ℓ) (h' : IsFirstOrderExpansion lam W c' T' v' ℓ') :
    IsFirstOrderExpansion lam W (c * c') (T * T') (v * v') (fun a => v * ℓ' a + v' * ℓ a) := by
  refine ⟨norm_mul_le_mul_of_norm_le h.1 h'.1, fun a => norm_add_le_of_norm_le (norm_mul_le_mul_of_norm_le h.1 (h'.2.1 a))
    (by rw [mul_comm c]; exact norm_mul_le_mul_of_norm_le h'.1 (h.2.1 a)), ?_⟩
  have e1 : linearForm W (fun a => v * ℓ' a + v' * ℓ a) = C v * linearForm W ℓ' + C v' * linearForm W ℓ := by
    simp only [linearForm, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have e : T * T' - C (v * v') - C lam * linearForm W (fun a => v * ℓ' a + v' * ℓ a) =
      (T - C v) * (T' - C v') +
        (C v * (T' - C v' - C lam * linearForm W ℓ') + C v' * (T - C v - C lam * linearForm W ℓ)) := by
    rw [e1, map_mul]; ring
  rw [e]
  refine (((h.coeffNormLe_sub_C hl hW).mul (h'.coeffNormLe_sub_C hl hW)).mono (le_of_eq (by ring))).add
    ((((coeffNormLe_C h.1).mul h'.2.2).mono (le_of_eq (by ring))).add
      (((coeffNormLe_C h'.1).mul h.2.2).mono (le_of_eq (by ring))))

theorem IsCloseWithin.mono {c c' η : ℝ} (hη : 0 ≤ η) {T T' : MvPolynomial σ Ω} (h : IsCloseWithin c η T T') (hc : c ≤ c') :
    IsCloseWithin c' η T T' :=
  ⟨h.1.mono hc, h.2.1.mono hc, h.2.2.mono (mul_le_mul_of_nonneg_right hc hη)⟩

theorem IsCloseWithin.add {c η : ℝ} {T T' U U' : MvPolynomial σ Ω} (h : IsCloseWithin c η T T') (h' : IsCloseWithin c η U U') :
    IsCloseWithin c η (T + U) (T' + U') := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  rw [show T' + U' - (T + U) = (T' - T) + (U' - U) by ring]; exact h.2.2.add h'.2.2

theorem IsCloseWithin.mul {c c' η : ℝ} {T T' U U' : MvPolynomial σ Ω} (h : IsCloseWithin c η T T') (h' : IsCloseWithin c' η U U') :
    IsCloseWithin (c * c') η (T * U) (T' * U') := by
  refine ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, ?_⟩
  rw [show T' * U' - T * U = T' * (U' - U) + (T' - T) * U by ring]
  exact ((h.2.1.mul h'.2.2).mono (le_of_eq (by ring))).add ((h.2.2.mul h'.1).mono (le_of_eq (by ring)))

variable {ι : Type} [Fintype ι]

noncomputable def chainRuleValue (v : ι → Ω) (ℓ : ι → Fin m → Ω) (G : MvPolynomial ι Ω) : Fin m → Ω :=
  fun a => ∑ i, eval v (pderiv i G) * ℓ i a

omit [IsUltrametricDist Ω] in
theorem chainRuleValue_C (v : ι → Ω) (ℓ : ι → Fin m → Ω) (x : Ω) : chainRuleValue v ℓ (C x) = 0 := by
  funext a; simp [chainRuleValue]

omit [IsUltrametricDist Ω] in
theorem chainRuleValue_add (v : ι → Ω) (ℓ : ι → Fin m → Ω) (G H : MvPolynomial ι Ω) :
    chainRuleValue v ℓ (G + H) = chainRuleValue v ℓ G + chainRuleValue v ℓ H := by
  funext a; simp [chainRuleValue, add_mul, Finset.sum_add_distrib]

omit [IsUltrametricDist Ω] in
theorem chainRuleValue_mul (v : ι → Ω) (ℓ : ι → Fin m → Ω) (G H : MvPolynomial ι Ω) :
    chainRuleValue v ℓ (G * H) = fun a => eval v G * chainRuleValue v ℓ H a + eval v H * chainRuleValue v ℓ G a := by
  funext a
  simp only [chainRuleValue, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [IsUltrametricDist Ω] in
theorem chainRuleValue_X (v : ι → Ω) (ℓ : ι → Fin m → Ω) (j : ι) : chainRuleValue v ℓ (X j) = ℓ j := by
  classical
  funext a
  simp only [chainRuleValue, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb.symm]
  · simp

theorem exists_isFirstOrderExpansion_and_isCloseWithin_aeval (G : MvPolynomial ι Ω) (c₀ : ℝ) (hc₀ : 1 ≤ c₀) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (lam : Ω) (W : Fin m → MvPolynomial σ Ω) (η : ℝ) (u u' : ι → MvPolynomial σ Ω) (v : ι → Ω)
      (ℓ : ι → Fin m → Ω),
      ‖lam‖ ≤ 1 → (∀ a, CoeffNormLe 1 (W a)) → 0 ≤ η → (∀ i, IsFirstOrderExpansion lam W c₀ (u i) (v i) (ℓ i)) →
        (∀ i, IsCloseWithin c₀ η (u i) (u' i)) →
      IsFirstOrderExpansion lam W c (aeval u G) (eval v G) (chainRuleValue v ℓ G) ∧ IsCloseWithin c η (aeval u G) (aeval u' G) := by
  induction G using MvPolynomial.induction_on with
  | C x =>
    refine ⟨max 1 ‖x‖, le_max_left _ _, fun lam W η u u' v ℓ _ _ hη _ _ => ?_⟩
    simp only [aeval_C, algebraMap_eq, eval_C, chainRuleValue_C]
    refine ⟨isFirstOrderExpansion_C (le_max_right _ _), coeffNormLe_C (le_max_right _ _), coeffNormLe_C (le_max_right _ _), ?_⟩
    rw [sub_self]; exact coeffNormLe_zero (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hη)
  | add G H hG hH =>
    obtain ⟨c, hc, hG⟩ := hG
    obtain ⟨c', -, hH⟩ := hH
    refine ⟨max c c', hc.trans (le_max_left _ _), fun lam W η u u' v ℓ h1 h2 hη h3 h4 => ?_⟩
    obtain ⟨a1, a2⟩ := hG lam W η u u' v ℓ h1 h2 hη h3 h4
    obtain ⟨b1, b2⟩ := hH lam W η u u' v ℓ h1 h2 hη h3 h4
    simp only [map_add, chainRuleValue_add]
    exact ⟨(a1.mono (le_max_left _ _)).add (b1.mono (le_max_right _ _)),
      (a2.mono hη (le_max_left _ _)).add (b2.mono hη (le_max_right _ _))⟩
  | mul_X G j hG =>
    obtain ⟨c, hc, hG⟩ := hG
    refine ⟨c * c₀, one_le_mul_of_one_le_of_one_le hc hc₀,
      fun lam W η u u' v ℓ h1 h2 hη h3 h4 => ?_⟩
    obtain ⟨a1, a2⟩ := hG lam W η u u' v ℓ h1 h2 hη h3 h4
    simp only [map_mul, aeval_X, eval_X, chainRuleValue_mul, chainRuleValue_X]
    exact ⟨a1.mul h1 h2 (h3 j), a2.mul (h4 j)⟩

theorem isFirstOrderExpansion_one_aeval_sum_monomial (hl : ‖lam‖ ≤ 1) (hW : ∀ a, CoeffNormLe 1 (W a)) (u : ι → MvPolynomial σ Ω) (v : ι → Ω)
    (ℓ : ι → Fin m → Ω) (h : ∀ i, IsFirstOrderExpansion lam W 1 (u i) (v i) (ℓ i)) (s : Finset (ι →₀ ℕ))
    (c : (ι →₀ ℕ) → Ω) (hc : ∀ d, ‖c d‖ ≤ 1) :
    IsFirstOrderExpansion lam W 1 (aeval u (∑ d ∈ s, monomial d (c d))) (eval v (∑ d ∈ s, monomial d (c d)))
      (chainRuleValue v ℓ (∑ d ∈ s, monomial d (c d))) := by
  classical
  let Q : MvPolynomial ι Ω → Prop := fun G => IsFirstOrderExpansion lam W 1 (aeval u G) (eval v G) (chainRuleValue v ℓ G)
  have hC : ∀ x : Ω, ‖x‖ ≤ 1 → Q (C x) := fun x hx => by
    simp only [Q, aeval_C, algebraMap_eq, eval_C, chainRuleValue_C]; exact isFirstOrderExpansion_C hx
  have hmul : ∀ G H, Q G → Q H → Q (G * H) := fun G H a b => by
    simp only [Q, map_mul, chainRuleValue_mul]; simpa using IsFirstOrderExpansion.mul hl hW a b
  have hX : ∀ j, Q (X j) := fun j => by simp only [Q, aeval_X, eval_X, chainRuleValue_X]; exact h j
  have h1 : Q 1 := by simpa using hC 1 (by simp)
  refine Finset.sum_induction _ Q (fun G H a b => ?_) (by simpa using hC 0 (by simp))
    fun d _ => ?_
  · simp only [Q, map_add, chainRuleValue_add]; exact a.add b
  · rw [monomial_eq]
    refine hmul _ _ (hC _ (hc d)) (Finset.prod_induction _ Q hmul h1 fun j _ => ?_)
    show Q (X j ^ d j)
    induction d j with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih (hX j)

theorem norm_det_le {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin m) (Fin m) Ω) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ c ^ m := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun s _ => ?_
  have hp : ‖∏ i, A (s i) i‖ ≤ c ^ m := by
    rw [norm_prod]
    calc _ ≤ ∏ _i : Fin m, c := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = c ^ m := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> simpa [hs] using hp

theorem norm_adjugate_apply_le {c : ℝ} (hc : 1 ≤ c) (A : Matrix (Fin m) (Fin m) Ω) (h : ∀ i j, ‖A i j‖ ≤ c)
    (i j : Fin m) : ‖A.adjugate i j‖ ≤ c ^ m := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le (zero_le_one.trans hc) _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · simpa using hc
    · simpa using zero_le_one.trans hc
  · exact h _ _

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

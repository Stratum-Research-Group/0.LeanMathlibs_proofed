import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CorrectionTerms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem order_constant_eq_zero {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K}
    (h : constantCoeff f = 0) : order 1 f := by
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
  subst this; simpa using h

theorem eq_constant_of_order {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K} (h : order 1 f) :
    constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

variable (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

noncomputable def generators (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    MvPowerSeries (Option Unit) K :=
  ∑ j, signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j) *
    (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j) - homogenization θ T τ ε j)

theorem newtonIterate_isUnit (hτ0 : ∀ i, τ i ≠ 0) (hJ : jacobianIdeal T θ τ * Jinv = 1)
    (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    ∑ j, signatureSet (polynomialDegree T j (θ (τ i))) * generators θ T τ Jinv ε j =
      phiRingHom θ (τ i) - psiRingHom θ T (fun _ => 0) (τ i) - homogenization θ T τ ε i := by
  classical
  set y := fun l => phiRingHom θ (τ l) - psiRingHom θ T (fun _ => 0) (τ l) - homogenization θ T τ ε l
  have hrow : ∀ l, ∑ j, polynomialDegree T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
      if i = l then 1 else 0 := by
    intro l
    have h1 := congrArg (fun M => M i l) hJ
    simp only [Matrix.mul_apply, jacobianIdeal, Matrix.one_apply] at h1
    have h2 : ∀ j, polynomialDegree T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
        PowerSeries.C (τ i / τ l) * (PowerSeries.C (τ j / τ i) * polynomialDegree T j (θ (τ i)) * Jinv j l) := by
      intro j
      have : τ j / τ l = τ i / τ l * (τ j / τ i) := by field_simp [hτ0 i, hτ0 l]
      rw [this, map_mul]; ring
    simp only [h2, ← Finset.mul_sum, h1]
    split_ifs with h
    · subst h; simp [div_self (hτ0 i)]
    · simp
  have hG : ∀ j, signatureSet (polynomialDegree T j (θ (τ i))) * generators θ T τ Jinv ε j =
      ∑ l, signatureSet (polynomialDegree T j (θ (τ i))) * (signatureSet (PowerSeries.C (τ j / τ l) * Jinv j l) * y l) :=
    fun j => by rw [generators, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hG j), Finset.sum_comm]
  have h3 : ∀ l, ∑ j, signatureSet (polynomialDegree T j (θ (τ i))) * (signatureSet (PowerSeries.C (τ j / τ l) * Jinv j l) * y l)
      = signatureSet (∑ j, polynomialDegree T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l)) * y l := by
    intro l
    rw [← sigmaRingHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, sigmaRingHom_apply, sigmaRingHom_apply, mul_assoc]
  simp only [h3, hrow]
  rw [Finset.sum_eq_single i]
  · simp [sigma_one, y]
  · intro l _ hl; rw [if_neg (Ne.symm hl), sigma_zero, zero_mul]
  · simp

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

theorem one_le_order_correctionTerm {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (j : Fin n) : order 1 (homogenization θ T τ ε j) := by
  refine order_constant_eq_zero (constantCoeff_subst_eq_zero (hasSubst_evalVector hε0)
    (fun o => eq_constant_of_order (order_evalVector hε0 o)) ?_)
  rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_quotientPoly_of_lt θ T τ j 0 (by simp)

theorem one_le_order_newtonIterate (hr0 : ∀ j, constantCoeff (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j)) = 0)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (i : Fin n) :
    order 1 (generators θ T τ Jinv ε i) := by
  refine order_sum _ _ (fun j _ => ?_)
  have h := order_mul (order_zero_le (signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (order_add (order_constant_eq_zero (hr0 j)) (fun e he => by
      have := one_le_order_correctionTerm θ T τ hε0 j e he; rw [map_neg, this, neg_zero]) :
      order 1 ((phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j)) + -homogenization θ T τ ε j))
  rw [← sub_eq_add_neg] at h
  simpa using h

theorem newtonIterate_contracting {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, order (d + 1) (ε j - ε' j)) (i : Fin n) :
    order (d + 2) (generators θ T τ Jinv ε i - generators θ T τ Jinv ε' i) := by
  rw [generators, generators, ← Finset.sum_sub_distrib]
  refine order_sum _ _ (fun j _ => ?_)
  have e1 : signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j) - homogenization θ T τ ε j) -
      signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j) - homogenization θ T τ ε' j) =
      signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j) * -(homogenization θ T τ ε j - homogenization θ T τ ε' j) := by ring
  rw [e1]
  have h := order_mul (order_zero_le (signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (fun e he => by
      have := order_correctionTerm_sub θ T τ hε0 hε0' hd j e he; rw [map_neg, this, neg_zero] :
      order (d + 2) (-(homogenization θ T τ ε j - homogenization θ T τ ε' j)))
  simpa using h

theorem norm_newtonIterate_le (hτ0 : ∀ i, τ i ≠ 0) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weight v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weight v ρ (Jinv i j) m ≤ κ)
    (hrb : ∀ i d, boundMonomial v (fun _ => ρ) (phiRingHom θ (τ i) - psiRingHom θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, boundMonomial v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n) :
    boundMonomial v (fun _ => ρ) (generators θ T τ Jinv ε i) (x * v (τ i)) d := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  refine isMonomialBounded_sum _ _ (fun j _ => ?_)
  set M := max c0' ((c ^ 2 * x) ^ 2)
  have h1 : boundMonomial v (fun _ => ρ) (signatureSet (PowerSeries.C (τ i / τ j) * Jinv i j)) (v (τ i / τ j) * κ) d :=
    isBounded_sigma (fun m => by rw [weight_C_mul]; exact mul_le_mul_of_nonneg_left (hJb i j m) zero_le) d
  have h2 : boundMonomial v (fun _ => ρ) (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j) - homogenization θ T τ ε j)
      (M * v (τ j)) d :=
    isMonomialBounded_sub (isMonomialBounded_mono (hrb j d) (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le) le_rfl)
      (isMonomialBounded_mono (norm_correctionTerm_le θ T hTay hcx hε0 hεb j (hτb j))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le) le_rfl)
  refine isMonomialBounded_mono (isMonomialBounded_mul h1 h2) ?_ le_rfl
  rw [map_div₀]
  calc v (τ i) / v (τ j) * κ * (M * v (τ j)) = (κ * M) * v (τ i) := by
        field_simp [(hvτ j).ne']
    _ ≤ x * v (τ i) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [mul_max_of_nonneg _ _ zero_le]; exact max_le hx1 hx2

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem exists_root_of_newton (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) {τ : Fin n → K}
    (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K)) (hτ0 : ∀ i, τ i ≠ 0)
    (hJ : jacobianIdeal T θ τ * Jinv = 1) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weight v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weight v ρ (Jinv i j) m ≤ κ)
    (hr0 : ∀ j, constantCoeff (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j)) = 0)
    (hrb : ∀ i d, boundMonomial v (fun _ => ρ) (phiRingHom θ (τ i) - psiRingHom θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x) :
    ∃ ε : Fin n → MvPowerSeries (Option Unit) K, (∀ i, constantCoeff (ε i) = 0) ∧
      (∀ i d, boundMonomial v (fun _ => ρ) (ε i) (x * v (τ i)) d) ∧
      ∀ i, phiRingHom θ (τ i) = psiRingHom θ T ε (τ i) := by
  classical
  let G := generators θ T τ Jinv
  let seq : ℕ → Fin n → MvPowerSeries (Option Unit) K :=
    fun k => Nat.rec (fun _ => 0) (fun _ s => fun i => G s i) k
  have hs0 : seq 0 = fun _ => 0 := rfl
  have hsS : ∀ k, seq (k + 1) = fun i => G (seq k) i := fun _ => rfl
  have hP : ∀ k, (∀ i, constantCoeff (seq k i) = 0) ∧
      ∀ i d, boundMonomial v (fun _ => ρ) (seq k i) (x * v (τ i)) d := by
    intro k
    induction k with
    | zero => exact ⟨fun i => by simp [hs0], fun i d => by rw [hs0]; exact isMonomialBounded_zero _ _ _⟩
    | succ k ih =>
      rw [hsS]
      exact ⟨fun i => eq_constant_of_order (one_le_order_newtonIterate θ T τ Jinv hr0 ih.1 i),
        fun i d => norm_newtonIterate_le θ T τ Jinv hτ0 hTay hcx hτb hJb hrb hx1 hx2 ih.1 (fun j => ih.2 j d) i⟩
  have hQ : ∀ k i, order (k + 1) (seq (k + 1) i - seq k i) := by
    intro k
    induction k with
    | zero =>
      intro i; rw [hsS, hs0]; simpa using one_le_order_newtonIterate θ T τ Jinv hr0 (fun _ => by simp) i
    | succ k ih =>
      intro i
      rw [hsS (k + 1), hsS k]
      exact newtonIterate_contracting θ T τ Jinv (hP (k + 1)).1 (hP k).1 (fun j => ih j) i
  have hA : ∀ (e : Option Unit →₀ ℕ) i j,
      coeff e (seq (e.degree + j) i) = coeff e (seq e.degree i) := by
    intro e i j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      have := hQ (e.degree + j) i e (by omega)
      rw [map_sub, sub_eq_zero] at this; exact this
  let lim : Fin n → MvPowerSeries (Option Unit) K := fun i e => coeff e (seq e.degree i)
  have hlim : ∀ i e, coeff e (lim i) = coeff e (seq e.degree i) := fun _ _ => rfl
  have hB : ∀ N i, order (N + 1) (lim i - seq N i) := by
    intro N i e he
    rw [map_sub, hlim, sub_eq_zero]
    have := hA e i (N - e.degree)
    rw [Nat.add_sub_cancel' (by omega)] at this; exact this.symm
  have hl0 : ∀ i, constantCoeff (lim i) = 0 := by
    intro i; rw [← coeff_zero_eq_constantCoeff_apply, hlim]; simp [hs0]
  have hfix : ∀ i, G lim i = lim i := by
    intro i; ext e
    have h1 := newtonIterate_contracting θ T τ Jinv hl0 (hP e.degree).1 (fun j => hB e.degree j) i e (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, hlim]
    have h2 := hA e i 1
    rw [hsS] at h2; exact h2
  refine ⟨lim, hl0, fun i d e he => ?_, fun i => ?_⟩
  · rw [monomialWeight, hlim]; exact (hP e.degree).2 i d e he
  · rw [psi_decomposition θ T τ hl0 i]
    have : ∑ j, signatureSet (polynomialDegree T j (θ (τ i))) * lim j = ∑ j, signatureSet (polynomialDegree T j (θ (τ i))) * G lim j :=
      Finset.sum_congr rfl (fun j _ => by rw [hfix])
    rw [this, newtonIterate_isUnit θ T τ Jinv hτ0 hJ]; ring

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

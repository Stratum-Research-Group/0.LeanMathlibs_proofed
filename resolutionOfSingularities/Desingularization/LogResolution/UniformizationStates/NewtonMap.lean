import Desingularization.LogResolution.UniformizationStates.HigherPartOrder
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem hasOrderAtLeast_one_of_constantCoeff_eq_zero {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K}
    (h : constantCoeff f = 0) : HasOrderAtLeast 1 f := by
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
  subst this; simpa using h

theorem constantCoeff_eq_zero_of_hasOrderAtLeast_one {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K} (h : HasOrderAtLeast 1 f) :
    constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

variable (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

noncomputable def newtonMap (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    MvPowerSeries (Option Unit) K :=
  ∑ j, substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
    (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j)

theorem sum_substSum_mul_newtonMap (hτ0 : ∀ i, τ i ≠ 0) (hJ : normalizedJacobian T θ τ * Jinv = 1)
    (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * newtonMap θ T τ Jinv ε j =
      iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i) - higherPartSubst θ T τ ε i := by
  classical
  set y := fun l => iteratedTaylorRingHom θ (τ l) - shiftedTaylorSubst θ T (fun _ => 0) (τ l) - higherPartSubst θ T τ ε l
  have hrow : ∀ l, ∑ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
      if i = l then 1 else 0 := by
    intro l
    have h1 := congrArg (fun M => M i l) hJ
    simp only [Matrix.mul_apply, normalizedJacobian, Matrix.one_apply] at h1
    have h2 : ∀ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
        PowerSeries.C (τ i / τ l) * (PowerSeries.C (τ j / τ i) * coeffwiseDerivative T j (θ (τ i)) * Jinv j l) := by
      intro j
      have : τ j / τ l = τ i / τ l * (τ j / τ i) := by field_simp [hτ0 i, hτ0 l]
      rw [this, map_mul]; ring
    simp only [h2, ← Finset.mul_sum, h1]
    split_ifs with h
    · subst h; simp [div_self (hτ0 i)]
    · simp
  have hG : ∀ j, substSum (coeffwiseDerivative T j (θ (τ i))) * newtonMap θ T τ Jinv ε j =
      ∑ l, substSum (coeffwiseDerivative T j (θ (τ i))) * (substSum (PowerSeries.C (τ j / τ l) * Jinv j l) * y l) :=
    fun j => by rw [newtonMap, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hG j), Finset.sum_comm]
  have h3 : ∀ l, ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * (substSum (PowerSeries.C (τ j / τ l) * Jinv j l) * y l)
      = substSum (∑ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l)) * y l := by
    intro l
    rw [← substSumRingHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, substSumRingHom_apply, substSumRingHom_apply, mul_assoc]
  simp only [h3, hrow]
  rw [Finset.sum_eq_single i]
  · simp [substSum_one, y]
  · intro l _ hl; rw [if_neg (Ne.symm hl), substSum_zero, zero_mul]
  · simp

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

theorem hasOrderAtLeast_one_higherPartSubst {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (j : Fin n) : HasOrderAtLeast 1 (higherPartSubst θ T τ ε j) := by
  refine hasOrderAtLeast_one_of_constantCoeff_eq_zero (constantCoeff_subst_eq_zero (hasSubst_shiftSubstMap hε0)
    (fun o => constantCoeff_eq_zero_of_hasOrderAtLeast_one (hasOrderAtLeast_one_shiftSubstMap hε0 o)) ?_)
  rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_higherPart_of_degree_le_one θ T τ j 0 (by simp)

theorem hasOrderAtLeast_one_newtonMap (hr0 : ∀ j, constantCoeff (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) = 0)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (i : Fin n) :
    HasOrderAtLeast 1 (newtonMap θ T τ Jinv ε i) := by
  refine hasOrderAtLeast_sum _ _ (fun j _ => ?_)
  have h := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (hasOrderAtLeast_add (hasOrderAtLeast_one_of_constantCoeff_eq_zero (hr0 j)) (fun e he => by
      have := hasOrderAtLeast_one_higherPartSubst θ T τ hε0 j e he; rw [map_neg, this, neg_zero]) :
      HasOrderAtLeast 1 ((iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) + -higherPartSubst θ T τ ε j))
  rw [← sub_eq_add_neg] at h
  simpa using h

theorem hasOrderAtLeast_newtonMap_sub {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, HasOrderAtLeast (d + 1) (ε j - ε' j)) (i : Fin n) :
    HasOrderAtLeast (d + 2) (newtonMap θ T τ Jinv ε i - newtonMap θ T τ Jinv ε' i) := by
  rw [newtonMap, newtonMap, ← Finset.sum_sub_distrib]
  refine hasOrderAtLeast_sum _ _ (fun j _ => ?_)
  have e1 : substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j) -
      substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε' j) =
      substSum (PowerSeries.C (τ i / τ j) * Jinv i j) * -(higherPartSubst θ T τ ε j - higherPartSubst θ T τ ε' j) := by ring
  rw [e1]
  have h := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (fun e he => by
      have := hasOrderAtLeast_higherPartSubst_sub θ T τ hε0 hε0' hd j e he; rw [map_neg, this, neg_zero] :
      HasOrderAtLeast (d + 2) (-(higherPartSubst θ T τ ε j - higherPartSubst θ T τ ε' j)))
  simpa using h

theorem weightedCoeffBoundedUpToDegree_newtonMap (hτ0 : ∀ i, τ i ≠ 0) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weightedValue v ρ (Jinv i j) m ≤ κ)
    (hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (newtonMap θ T τ Jinv ε i) (x * v (τ i)) d := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  refine weightedCoeffBoundedUpToDegree_sum _ _ (fun j _ => ?_)
  set M := max c0' ((c ^ 2 * x) ^ 2)
  have h1 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)) (v (τ i / τ j) * κ) d :=
    weightedCoeffBoundedUpToDegree_substSum (fun m => by rw [weightedValue_C_mul]; exact mul_le_mul_of_nonneg_left (hJb i j m) zero_le) d
  have h2 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j)
      (M * v (τ j)) d :=
    weightedCoeffBoundedUpToDegree_sub (weightedCoeffBoundedUpToDegree_mono (hrb j d) (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le) le_rfl)
      (weightedCoeffBoundedUpToDegree_mono (weightedCoeffBoundedUpToDegree_higherPartSubst θ T hTay hcx hε0 hεb j (hτb j))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le) le_rfl)
  refine weightedCoeffBoundedUpToDegree_mono (weightedCoeffBoundedUpToDegree_mul h1 h2) ?_ le_rfl
  rw [map_div₀]
  calc v (τ i) / v (τ j) * κ * (M * v (τ j)) = (κ * M) * v (τ i) := by
        field_simp [(hvτ j).ne']
    _ ≤ x * v (τ i) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [mul_max_of_nonneg _ _ zero_le]; exact max_le hx1 hx2

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem exists_shiftedTaylorSubst_eq_iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) {τ : Fin n → K}
    (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K)) (hτ0 : ∀ i, τ i ≠ 0)
    (hJ : normalizedJacobian T θ τ * Jinv = 1) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weightedValue v ρ (Jinv i j) m ≤ κ)
    (hr0 : ∀ j, constantCoeff (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) = 0)
    (hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x) :
    ∃ ε : Fin n → MvPowerSeries (Option Unit) K, (∀ i, constantCoeff (ε i) = 0) ∧
      (∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε i) (x * v (τ i)) d) ∧
      ∀ i, iteratedTaylorRingHom θ (τ i) = shiftedTaylorSubst θ T ε (τ i) := by
  classical
  let G := newtonMap θ T τ Jinv
  let seq : ℕ → Fin n → MvPowerSeries (Option Unit) K :=
    fun k => Nat.rec (fun _ => 0) (fun _ s => fun i => G s i) k
  have hs0 : seq 0 = fun _ => 0 := rfl
  have hsS : ∀ k, seq (k + 1) = fun i => G (seq k) i := fun _ => rfl
  have hP : ∀ k, (∀ i, constantCoeff (seq k i) = 0) ∧
      ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (seq k i) (x * v (τ i)) d := by
    intro k
    induction k with
    | zero => exact ⟨fun i => by simp [hs0], fun i d => by rw [hs0]; exact weightedCoeffBoundedUpToDegree_zero _ _ _⟩
    | succ k ih =>
      rw [hsS]
      exact ⟨fun i => constantCoeff_eq_zero_of_hasOrderAtLeast_one (hasOrderAtLeast_one_newtonMap θ T τ Jinv hr0 ih.1 i),
        fun i d => weightedCoeffBoundedUpToDegree_newtonMap θ T τ Jinv hτ0 hTay hcx hτb hJb hrb hx1 hx2 ih.1 (fun j => ih.2 j d) i⟩
  have hQ : ∀ k i, HasOrderAtLeast (k + 1) (seq (k + 1) i - seq k i) := by
    intro k
    induction k with
    | zero =>
      intro i; rw [hsS, hs0]; simpa using hasOrderAtLeast_one_newtonMap θ T τ Jinv hr0 (fun _ => by simp) i
    | succ k ih =>
      intro i
      rw [hsS (k + 1), hsS k]
      exact hasOrderAtLeast_newtonMap_sub θ T τ Jinv (hP (k + 1)).1 (hP k).1 (fun j => ih j) i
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
  have hB : ∀ N i, HasOrderAtLeast (N + 1) (lim i - seq N i) := by
    intro N i e he
    rw [map_sub, hlim, sub_eq_zero]
    have := hA e i (N - e.degree)
    rw [Nat.add_sub_cancel' (by omega)] at this; exact this.symm
  have hl0 : ∀ i, constantCoeff (lim i) = 0 := by
    intro i; rw [← coeff_zero_eq_constantCoeff_apply, hlim]; simp [hs0]
  have hfix : ∀ i, G lim i = lim i := by
    intro i; ext e
    have h1 := hasOrderAtLeast_newtonMap_sub θ T τ Jinv hl0 (hP e.degree).1 (fun j => hB e.degree j) i e (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, hlim]
    have h2 := hA e i 1
    rw [hsS] at h2; exact h2
  refine ⟨lim, hl0, fun i d e he => ?_, fun i => ?_⟩
  · rw [mvWeightedValue, hlim]; exact (hP e.degree).2 i d e he
  · rw [shiftedTaylorSubst_eq_add_linear_add_higherPartSubst θ T τ hl0 i]
    have : ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * lim j = ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * G lim j :=
      Finset.sum_congr rfl (fun j _ => by rw [hfix])
    rw [this, sum_substSum_mul_newtonMap θ T τ Jinv hτ0 hJ]; ring

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

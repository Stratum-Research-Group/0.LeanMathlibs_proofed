import Desingularization.LogResolution.ThickLocalUniformization.TruncatedMonomialSums
open MvPolynomial Filter Topology Matrix


namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

lemma totalDegree_single_one {k : ℕ} (i : Fin k) : totalDegree (Finsupp.single i 1) = 1 := by
  have := totalDegree_add_single (0 : Fin k →₀ ℕ) i
  rwa [zero_add, show totalDegree (0 : Fin k →₀ ℕ) = 0 by simp [totalDegree]] at this

section
variable {C : Type*} [CommRing C] (J : Ideal C) [IsPrecomplete J C]

open Classical in
noncomputable def seriesLimit {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) : C :=
  if h : ∀ i, x i ∈ J then Classical.choose (exists_limit_of_sub_mem_pow J (fun N => truncatedSum c x N) (truncatedSum_sub_mem_pow J c x h))
  else 0

lemma truncatedSum_sub_seriesLimit_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (h : ∀ i, x i ∈ J) (N : ℕ) :
    truncatedSum c x N - seriesLimit J c x ∈ J ^ N := by
  unfold seriesLimit; rw [dif_pos h]
  exact Classical.choose_spec (exists_limit_of_sub_mem_pow J (fun N => truncatedSum c x N) (truncatedSum_sub_mem_pow J c x h)) N

omit [IsPrecomplete J C] in
lemma monomialValue_mem_of_ne_zero {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) (hd : d ≠ 0) :
    monomialValue x d ∈ J := by
  have h1 : 1 ≤ totalDegree d := by
    by_contra hc; exact hd (eq_zero_of_totalDegree_eq_zero (by omega))
  simpa using Ideal.pow_le_pow_right h1 (monomialValue_mem_pow_totalDegree J x hx d)

lemma seriesLimit_sub_const_mem {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    seriesLimit J c x - c 0 ∈ J := by
  have h0 : (0 : Fin k →₀ ℕ) ∈ Finset.Iic (boxExponent 1) := by rw [mem_Iic_boxExponent_iff]; intro i; simp
  have h1 : truncatedSum c x 1 - c 0 ∈ J := by
    unfold truncatedSum
    rw [← Finset.add_sum_erase _ _ h0, monomialValue_zero, mul_one, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ (monomialValue_mem_of_ne_zero J x hx d ?_)
    exact Finset.ne_of_mem_erase hd
  have h2 := truncatedSum_sub_seriesLimit_mem_pow J c x hx 1
  rw [pow_one] at h2
  have e : seriesLimit J c x - c 0 = (truncatedSum c x 1 - c 0) - (truncatedSum c x 1 - seriesLimit J c x) := by ring
  rw [e]; exact sub_mem h1 h2

omit [IsPrecomplete J C] in
lemma truncatedSum_sub_sub_linear_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n N : ℕ) (hN : 1 ≤ N) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    truncatedSum c x N - truncatedSum c x' N - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  classical
  let ℓ : (Fin k →₀ ℕ) → C := fun d => ∑ i, if d = Finsupp.single i 1 then x i - x' i else 0
  have hs : ∑ i, c (Finsupp.single i 1) * (x i - x' i) = ∑ d ∈ Finset.Iic (boxExponent N), c d * ℓ d := by
    simp only [ℓ, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq', if_pos]
    rw [mem_Iic_boxExponent_iff]; intro j; simp only [Finsupp.single_apply]; split_ifs <;> omega
  rw [hs]
  unfold truncatedSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  rcases hdeg : totalDegree d with _ | _ | s
  · obtain rfl := eq_zero_of_totalDegree_eq_zero hdeg
    have : ∀ i, ¬ ((0 : Fin k →₀ ℕ) = Finsupp.single i 1) := fun i h => by
      have := congrArg (fun f => f i) h; simp at this
    simp [ℓ, this, monomialValue_zero]
  · obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d 0 hdeg
    obtain rfl := eq_zero_of_totalDegree_eq_zero h0
    have hl : ℓ (0 + Finsupp.single i 1) = x i - x' i := by
      simp only [ℓ, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [if_neg]; intro h
        exact hj ((Finsupp.single_left_inj one_ne_zero).mp h).symm
      · simp
    rw [hl, monomialValue_add_single, monomialValue_add_single, monomialValue_zero, monomialValue_zero, one_mul, one_mul, sub_self]
    exact Ideal.zero_mem _
  · have hl : ℓ d = 0 := by
      refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
      have := totalDegree_single_one i; rw [← h] at this; omega
    rw [hl, sub_zero]
    exact Ideal.pow_le_pow_right (by omega) (monomialValue_sub_mem_pow J x x' hx hx' n hd (s + 1) d hdeg)

lemma seriesLimit_sub_sub_linear_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n : ℕ) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    seriesLimit J c x - seriesLimit J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  have h1 := truncatedSum_sub_sub_linear_mem_pow J c x x' hx hx' n (n + 1) (by omega) hd
  have h2 := truncatedSum_sub_seriesLimit_mem_pow J c x hx (n + 1)
  have h3 := truncatedSum_sub_seriesLimit_mem_pow J c x' hx' (n + 1)
  have e : seriesLimit J c x - seriesLimit J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) =
      (truncatedSum c x (n + 1) - truncatedSum c x' (n + 1) - ∑ i, c (Finsupp.single i 1) * (x i - x' i))
        - (truncatedSum c x (n + 1) - seriesLimit J c x) + (truncatedSum c x' (n + 1) - seriesLimit J c x') := by ring
  rw [e]; exact add_mem (sub_mem h1 h2) h3

lemma map_seriesLimit_eq_tsum {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {k : ℕ}
    (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J)
    (ρ : C →+* F) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (hb : ∀ n : ℕ, ∀ y ∈ J ^ n, ‖ρ y‖ ≤ θ ^ n) :
    ρ (seriesLimit J c x) = ∑' d, ρ (c d) * ∏ i, ρ (x i) ^ d i := by
  set g : (Fin k →₀ ℕ) → F := fun d => ρ (c d) * ∏ i, ρ (x i) ^ d i with hg
  have hgd : ∀ d, g d = ρ (c d * monomialValue x d) := fun d => by simp [g, monomialValue, map_prod, map_pow]
  have hnorm : ∀ d, ‖g d‖ ≤ θ ^ (∑ i, d i) := by
    intro d
    rw [hgd, map_mul, norm_mul]
    have hc : ‖ρ (c d)‖ ≤ 1 := by simpa using hb 0 (c d) (by simp)
    calc ‖ρ (c d)‖ * ‖ρ (monomialValue x d)‖ ≤ 1 * θ ^ (∑ i, d i) :=
          mul_le_mul hc (hb _ _ (monomialValue_mem_pow_totalDegree J x hx d)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : Summable g := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.tendsto_sum_degree_cofinite_atTop k)
    exact squeeze_zero_norm hnorm h
  have hmono : Monotone (fun N : ℕ => Finset.Iic (boxExponent (k := k) N)) := by
    intro a b hab d hd
    rw [mem_Iic_boxExponent_iff] at hd ⊢; exact fun i => (hd i).trans hab
  have hcov : ∀ d : Fin k →₀ ℕ, ∃ N, d ∈ Finset.Iic (boxExponent N) :=
    fun d => ⟨totalDegree d, (mem_Iic_boxExponent_iff _ d).mpr (apply_le_totalDegree d)⟩
  have ht1 : Tendsto (fun N => ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d) atTop (𝓝 (∑' d, g d)) :=
    hsum.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hcov)
  have ht2 : Tendsto (fun N => ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d) atTop (𝓝 (ρ (seriesLimit J c x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    have e : ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d - ρ (seriesLimit J c x) = ρ (truncatedSum c x N - seriesLimit J c x) := by
      simp only [hgd, truncatedSum, map_sub, map_sum]
    rw [e]; exact hb N _ (truncatedSum_sub_seriesLimit_mem_pow J c x hx N)
  exact tendsto_nhds_unique ht2 ht1

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

section
variable {C : Type*} [CommRing C] (J : Ideal C) {σ : Type*} [Fintype σ] [DecidableEq σ]
  {R : Type*} [CommRing R] (f : R →+* C) (b : σ → C)

def HasTaylorEstimate (P : MvPolynomial σ R) : Prop := ∀ (n : ℕ) (δ δ' : σ → C), (∀ v, δ v ∈ J) → (∀ v, δ' v ∈ J) →
  (∀ v, δ v - δ' v ∈ J ^ n) →
  eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ (n + 1)

variable {J f b}

lemma HasTaylorEstimate.eval₂_add_sub_eval₂_add_mem_pow {P : MvPolynomial σ R} (h : HasTaylorEstimate J f b P) (n : ℕ) (δ δ' : σ → C) (hδ : ∀ v, δ v ∈ J)
    (hδ' : ∀ v, δ' v ∈ J) (hd : ∀ v, δ v - δ' v ∈ J ^ n) :
    eval₂ f (b + δ) P - eval₂ f (b + δ') P ∈ J ^ n := by
  have h1 := h n δ δ' hδ hδ' hd
  have h2 : ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ n :=
    Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)
  have e : eval₂ f (b + δ) P - eval₂ f (b + δ') P =
      (eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v)) +
        ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) := by ring
  rw [e]; exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) h1) h2

lemma HasTaylorEstimate.eval₂_add_sub_eval₂_mem {P : MvPolynomial σ R} (h : HasTaylorEstimate J f b P) (δ : σ → C) (hδ : ∀ v, δ v ∈ J) :
    eval₂ f (b + δ) P - eval₂ f b P ∈ J := by
  have := h.eval₂_add_sub_eval₂_add_mem_pow 1 δ 0 hδ (fun _ => J.zero_mem) (fun v => by simpa using hδ v)
  simpa using this

lemma mul_sub_mul_sub_linear_mem_pow {p p' p0 q q' q0 dP dQ : C} (n : ℕ) (eP : p - p' - dP ∈ J ^ (n + 1))
    (eQ : q - q' - dQ ∈ J ^ (n + 1)) (hdP : dP ∈ J ^ n) (cQ : q - q0 ∈ J) (cP : p' - p0 ∈ J)
    (lQ : q - q' ∈ J ^ n) : p * q - p' * q' - (q0 * dP + p0 * dQ) ∈ J ^ (n + 1) := by
  have e2 : p * q - p' * q' - (q0 * dP + p0 * dQ) = (p - p' - dP) * q + dP * (q - q0) +
      (p' - p0) * (q - q') + p0 * (q - q' - dQ) := by ring
  rw [e2]
  refine add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ eP) ?_) ?_) (Ideal.mul_mem_left _ _ eQ)
  · rw [pow_succ]; exact Ideal.mul_mem_mul hdP cQ
  · rw [pow_succ']; exact Ideal.mul_mem_mul cP lQ

lemma hasTaylorEstimate_mul {P Q : MvPolynomial σ R} (hP : HasTaylorEstimate J f b P) (hQ : HasTaylorEstimate J f b Q) : HasTaylorEstimate J f b (P * Q) := by
  intro n δ δ' hδ hδ' hd
  have e1 : ∑ v, eval₂ f b (pderiv v (P * Q)) * (δ v - δ' v) =
      eval₂ f b Q * ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) +
        eval₂ f b P * ∑ v, eval₂ f b (pderiv v Q) * (δ v - δ' v) := by
    simp only [pderiv_mul, eval₂_add, eval₂_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [eval₂_mul, eval₂_mul, e1]
  have lQ := hQ.eval₂_add_sub_eval₂_add_mem_pow n δ δ' hδ hδ' hd
  have cQ := hQ.eval₂_add_sub_eval₂_mem δ hδ
  have cP := hP.eval₂_add_sub_eval₂_mem δ' hδ'
  exact mul_sub_mul_sub_linear_mem_pow n (hP n δ δ' hδ hδ' hd) (hQ n δ δ' hδ hδ' hd)
    (Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)) cQ cP lQ

lemma hasTaylorEstimate_X (w : σ) : HasTaylorEstimate J f b (X w) := by
  intro n δ δ' _ _ _
  have : ∑ v, eval₂ f b (pderiv v (X w : MvPolynomial σ R)) * (δ v - δ' v) = δ w - δ' w := by
    rw [Finset.sum_eq_single w]
    · simp [pderiv_X]
    · intro j _ hj; simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [this, eval₂_X, eval₂_X]
  convert (J ^ (n + 1)).zero_mem using 1
  simp only [Pi.add_apply]; ring

lemma hasTaylorEstimate (P : MvPolynomial σ R) : HasTaylorEstimate J f b P := by
  induction P using MvPolynomial.induction_on with
  | C a => intro n δ δ' _ _ _; simp [pderiv_C]
  | add p q hp hq =>
    intro n δ δ' hδ hδ' hd
    have := add_mem (hp n δ δ' hδ hδ' hd) (hq n δ δ' hδ hδ' hd)
    convert this using 1
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p w hp => exact hasTaylorEstimate_mul hp (hasTaylorEstimate_X w)

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

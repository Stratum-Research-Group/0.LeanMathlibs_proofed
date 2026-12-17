import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

namespace WeightPart

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

open Classical in

def exps (ω : σ → ℝ) (w0 : ℝ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset fun s => Finset.range (⌊w0 / ω s⌋₊ + 1)).image
    (fun f : σ → ℕ => Finsupp.equivFunOnFinite.symm f)).filter
    (fun e => exponentWeight ω e = w0)

theorem mem_exps {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) {w0 : ℝ} {e : σ →₀ ℕ} :
    e ∈ exps ω w0 ↔ exponentWeight ω e = w0 := by
  classical
  unfold exps
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine Finset.mem_image.2 ⟨fun s => e s, Fintype.mem_piFinset.2 fun s => ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_add_one_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ (hω s), ← h]
    exact Finset.single_le_sum (f := fun t => (e t : ℝ) * ω t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hω t).le) (Finset.mem_univ s)
  · ext s
    simp

def weightPart (ω : σ → ℝ) (w0 : ℝ) (F : MvPowerSeries σ k) : MvPolynomial σ k :=
  ∑ e ∈ exps ω w0, MvPolynomial.monomial e (coeff e F)

theorem coeff_weightPart {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w0 : ℝ) (F : MvPowerSeries σ k)
    (e : σ →₀ ℕ) :
    MvPolynomial.coeff e (weightPart ω w0 F) =
      if exponentWeight ω e = w0 then coeff e F else 0 := by
  classical
  unfold weightPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [mem_exps hω]

theorem weightPart_add {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w0 : ℝ) (F G : MvPowerSeries σ k) :
    weightPart ω w0 (F + G) = weightPart ω w0 F + weightPart ω w0 G := by
  ext e
  simp only [MvPolynomial.coeff_add_apply, coeff_weightPart hω, map_add]
  split_ifs <;> simp

theorem weightPart_sub {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w0 : ℝ) (F G : MvPowerSeries σ k) :
    weightPart ω w0 (F - G) = weightPart ω w0 F - weightPart ω w0 G := by
  ext e
  simp only [MvPolynomial.coeff_sub, coeff_weightPart hω, map_sub]
  split_ifs <;> simp

theorem weightPart_C_mul {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w0 : ℝ) (c : k)
    (F : MvPowerSeries σ k) :
    weightPart ω w0 (MvPowerSeries.C c * F) = MvPolynomial.C c * weightPart ω w0 F := by
  ext e
  simp only [MvPolynomial.coeff_C_mul, coeff_weightPart hω, MvPowerSeries.coeff_C_mul]
  split_ifs <;> simp

theorem weightPart_sum {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w0 : ℝ) {ι : Type*} (t : Finset ι)
    (F : ι → MvPowerSeries σ k) :
    weightPart ω w0 (∑ i ∈ t, F i) = ∑ i ∈ t, weightPart ω w0 (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      ext e
      simp [coeff_weightPart hω]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, weightPart_add hω, ih]

theorem weightPart_one {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) :
    weightPart ω 0 (1 : MvPowerSeries σ k) = 1 := by
  classical
  ext e
  rw [coeff_weightPart hω, MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
  by_cases he : e = 0
  · subst he
    simp
  · have h1 : (0 : σ →₀ ℕ) ≠ e := fun h => he h.symm
    simp [he, h1]

theorem weightPart_X {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) [DecidableEq σ] (s : σ) :
    weightPart ω (ω s) (X s : MvPowerSeries σ k) = MvPolynomial.X s := by
  ext e
  rw [coeff_weightPart hω, MvPowerSeries.coeff_X, MvPolynomial.coeff_X']
  by_cases he : e = Finsupp.single s 1
  · subst he
    simp [exponentWeight_single]
  · have h1 : Finsupp.single s 1 ≠ e := fun h => he h.symm
    simp [he, h1]

theorem weightPart_mul {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) {w1 w2 : ℝ} {F G : MvPowerSeries σ k}
    (hF : ∀ e, coeff e F ≠ 0 → w1 ≤ exponentWeight ω e)
    (hG : ∀ e, coeff e G ≠ 0 → w2 ≤ exponentWeight ω e) :
    weightPart ω (w1 + w2) (F * G) = weightPart ω w1 F * weightPart ω w2 G := by
  classical
  ext e
  rw [MvPolynomial.coeff_mul, coeff_weightPart hω, MvPowerSeries.coeff_mul]
  simp only [coeff_weightPart hω]
  split_ifs with he
  · refine Finset.sum_congr rfl fun ab hab => ?_
    replace hab : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have hw : exponentWeight ω ab.1 + exponentWeight ω ab.2 = w1 + w2 := by
      rw [← exponentWeight_add, hab, he]
    by_cases h1 : coeff ab.1 F = 0
    · simp [h1]
    by_cases h2 : coeff ab.2 G = 0
    · simp [h2]
    have a1 := hF _ h1
    have a2 := hG _ h2
    rw [if_pos (by linarith), if_pos (by linarith)]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    replace hab : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    by_cases h12 : exponentWeight ω ab.1 = w1 ∧ exponentWeight ω ab.2 = w2
    · exact absurd (by rw [← hab, exponentWeight_add, h12.1, h12.2]) he
    · rcases not_and_or.1 h12 with h | h <;> simp [h]

theorem exists_gap {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (w : ℝ) :
    ∃ ε > 0, ∀ e : σ →₀ ℕ, w < exponentWeight ω e → w + ε ≤ exponentWeight ω e := by
  classical
  let B : Finset (σ →₀ ℕ) := ((Fintype.piFinset fun s => Finset.range (⌊(w + 1) / ω s⌋₊ + 1)).image
    (fun f : σ → ℕ => Finsupp.equivFunOnFinite.symm f)).filter (fun e => w < exponentWeight ω e)
  have hB : ∀ e : σ →₀ ℕ, w < exponentWeight ω e → exponentWeight ω e ≤ w + 1 → e ∈ B := by
    intro e h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨fun s => e s,
      Fintype.mem_piFinset.2 fun s => ?_, ?_⟩, h1⟩
    · rw [Finset.mem_range, Nat.lt_add_one_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ (hω s)]
      refine le_trans ?_ h2
      exact Finset.single_le_sum (f := fun t => (e t : ℝ) * ω t)
        (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hω t).le) (Finset.mem_univ s)
    · ext s
      simp
  rcases B.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun e he => ?_⟩
    by_contra h
    push Not at h
    have := hB e he h.le
    rw [hE] at this
    simp at this
  · obtain ⟨e0, he0, hmin⟩ := B.exists_min_image (fun e => exponentWeight ω e) hne
    have h0 : w < exponentWeight ω e0 := (Finset.mem_filter.1 he0).2
    refine ⟨min 1 (exponentWeight ω e0 - w), lt_min one_pos (by linarith), fun e he => ?_⟩
    by_cases h : exponentWeight ω e ≤ w + 1
    · have := hmin e (hB e he h)
      have := min_le_right 1 (exponentWeight ω e0 - w)
      linarith
    · have := min_le_left 1 (exponentWeight ω e0 - w)
      push Not at h
      linarith

section Centre

variable (C : Centre σ k)

theorem pow_mem {y : MvPowerSeries σ k} {w : ℝ} (hy : y ∈ C.ideal w) :
    ∀ m : ℕ, y ^ m ∈ C.ideal (m * w)
  | 0 => by
      rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
  | m + 1 => by
      have h := C.ideal_mul_le _ _ (Ideal.mul_mem_mul (pow_mem hy m) hy)
      rw [pow_succ]
      have e : ((m + 1 : ℕ) : ℝ) * w = m * w + w := by push_cast; ring
      rw [e]
      exact h

theorem prod_mem [DecidableEq σ] (U : σ → MvPowerSeries σ k) (hU : ∀ s, U s ∈ C.ideal (C.w s))
    (b : σ →₀ ℕ) (t : Finset σ) :
    ∏ s ∈ t, U s ^ b s ∈ C.ideal (∑ s ∈ t, (b s : ℝ) * C.w s) := by
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
  | insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (pow_mem C (hU s) (b s)) ih)

theorem familyMonomial_mem (U : σ → MvPowerSeries σ k) (hU : ∀ s, U s ∈ C.ideal (C.w s))
    (b : σ →₀ ℕ) : familyMonomial U b ∈ C.ideal (exponentWeight C.w b) := by
  classical
  exact prod_mem C U hU b Finset.univ

theorem map_mem (τ : MvPowerSeries σ k →+* MvPowerSeries σ k)
    (hτY : ∀ s, τ (C.Y s) ∈ C.ideal (C.w s)) {a : ℝ} {G : MvPowerSeries σ k}
    (hG : G ∈ C.ideal a) : τ G ∈ C.ideal a := by
  have hle : Ideal.map τ (C.ideal a) ≤ C.ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have h : τ (familyMonomial C.Y b) = familyMonomial (fun s => τ (C.Y s)) b := by
      simp only [familyMonomial, map_prod, map_pow]
    rw [SetLike.mem_coe, h]
    exact C.ideal_antitone hb (familyMonomial_mem C _ hτY b)
  exact hle (Ideal.mem_map_of_mem _ hG)

variable {C} (hω : ∀ s, 0 < C.w s) {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k}
  (hφ : ∀ s, φ (C.Y s) = X s)
include hω hφ

theorem weightPart_mul_of_mem {w1 w2 : ℝ} {G1 G2 : MvPowerSeries σ k} (h1 : G1 ∈ C.ideal w1)
    (h2 : G2 ∈ C.ideal w2) :
    weightPart C.w (w1 + w2) (φ (G1 * G2)) =
      weightPart C.w w1 (φ G1) * weightPart C.w w2 (φ G2) := by
  rw [map_mul]
  exact weightPart_mul hω ((C.mem_ideal_iff hφ _ _).1 h1) ((C.mem_ideal_iff hφ _ _).1 h2)

theorem weightPart_pow {w : ℝ} {V : MvPowerSeries σ k} (hV : V ∈ C.ideal w) :
    ∀ m : ℕ, weightPart C.w (m * w) (φ (V ^ m)) = (weightPart C.w w (φ V)) ^ m
  | 0 => by
      rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero, map_one, weightPart_one hω]
  | m + 1 => by
      have e : ((m + 1 : ℕ) : ℝ) * w = m * w + w := by push_cast; ring
      rw [e, pow_succ, pow_succ, weightPart_mul_of_mem hω hφ (pow_mem C hV m) hV,
        weightPart_pow hV m]

theorem weightPart_familyMonomial (U : σ → MvPowerSeries σ k) (hU : ∀ s, U s ∈ C.ideal (C.w s))
    (b : σ →₀ ℕ) :
    weightPart C.w (exponentWeight C.w b) (φ (familyMonomial U b)) =
      ∏ s, (weightPart C.w (C.w s) (φ (U s))) ^ b s := by
  classical
  have key : ∀ t : Finset σ, weightPart C.w (∑ s ∈ t, (b s : ℝ) * C.w s) (φ (∏ s ∈ t, U s ^ b s)) =
      ∏ s ∈ t, (weightPart C.w (C.w s) (φ (U s))) ^ b s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty, map_one, weightPart_one hω]
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
          weightPart_mul_of_mem hω hφ (pow_mem C (hU a) (b a)) (prod_mem C U hU b t),
          weightPart_pow hω hφ (hU a), ih]
  exact key Finset.univ

theorem weightPart_eq_zero_of_mem {a w : ℝ} (hwa : w < a) {G : MvPowerSeries σ k}
    (hG : G ∈ C.ideal a) : weightPart C.w w (φ G) = 0 := by
  ext e
  rw [coeff_weightPart hω, MvPolynomial.coeff_zero_apply]
  split_ifs with he
  · by_contra h
    have := (C.mem_ideal_iff hφ a G).1 hG e h
    linarith
  · rfl

theorem sub_mem_ideal {w : ℝ} {G : MvPowerSeries σ k} (hG : G ∈ C.ideal w) :
    ∃ ε > 0, G - ∑ e ∈ exps C.w w, MvPowerSeries.C (coeff e (φ G)) * familyMonomial C.Y e ∈
      C.ideal (w + ε) := by
  classical
  obtain ⟨ε, hε, hgap⟩ := exists_gap hω w
  refine ⟨ε, hε, (C.mem_ideal_iff hφ _ _).2 fun b hb => ?_⟩
  have hφm : ∀ e, φ (familyMonomial C.Y e) = monomial e 1 := fun e => by
    simp only [familyMonomial, map_prod, map_pow, hφ, centreIdeal_prod_X_pow]
  have hφC : ∀ c, φ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    rw [MvPowerSeries.c_eq_algebraMap]
    exact φ.commutes c
  simp only [map_sub, map_sum, map_mul, hφm, hφC, map_sum, MvPowerSeries.coeff_C_mul,
    coeff_monomial, mul_ite, mul_one, mul_zero] at hb
  rw [Finset.sum_ite_eq] at hb
  by_cases hw : exponentWeight C.w b = w
  · rw [if_pos ((mem_exps hω).2 hw), sub_self] at hb
    exact absurd rfl hb
  · rw [if_neg (fun h => hw ((mem_exps hω).1 h)), sub_zero] at hb
    have h1 := (C.mem_ideal_iff hφ w G).1 hG b hb
    exact hgap b (lt_of_le_of_ne h1 (Ne.symm hw))

theorem weightPart_map (τ : MvPowerSeries σ k →+* MvPowerSeries σ k) (κ : k →+* k)
    (hτC : ∀ c, τ (MvPowerSeries.C c) = MvPowerSeries.C (κ c))
    (hτY : ∀ s, τ (C.Y s) ∈ C.ideal (C.w s)) {w : ℝ} {G : MvPowerSeries σ k}
    (hG : G ∈ C.ideal w) :
    weightPart C.w w (φ (τ G)) =
      MvPolynomial.bind₁ (fun s => weightPart C.w (C.w s) (φ (τ (C.Y s))))
        (MvPolynomial.map κ (weightPart C.w w (φ G))) := by
  classical
  obtain ⟨ε, hε, hD⟩ := sub_mem_ideal hω hφ hG
  set Sm := ∑ e ∈ exps C.w w, MvPowerSeries.C (coeff e (φ G)) * familyMonomial C.Y e with hSm
  have hsplit : τ G = τ Sm + τ (G - Sm) := by rw [← map_add, add_sub_cancel]
  have hφC : ∀ c, φ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    rw [MvPowerSeries.c_eq_algebraMap]
    exact φ.commutes c
  have hzero : weightPart C.w w (φ (τ (G - Sm))) = 0 :=
    weightPart_eq_zero_of_mem hω hφ (by linarith : w < w + ε) (map_mem C τ hτY hD)
  rw [hsplit, map_add, weightPart_add hω, hzero, add_zero, hSm, map_sum, map_sum,
    weightPart_sum hω]
  unfold weightPart
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hwe : exponentWeight C.w e = w := (mem_exps hω).1 he
  have h1 : τ (MvPowerSeries.C (coeff e (φ G)) * familyMonomial C.Y e) =
      MvPowerSeries.C (κ (coeff e (φ G))) * familyMonomial (fun s => τ (C.Y s)) e := by
    rw [map_mul, hτC]
    simp only [familyMonomial, map_prod, map_pow]
  rw [h1, map_mul, hφC]
  have h2 := weightPart_C_mul hω w (κ (coeff e (φ G))) (φ (familyMonomial (fun s => τ (C.Y s)) e))
  unfold weightPart at h2
  rw [h2, ← hwe]
  have h3 := weightPart_familyMonomial hω hφ (fun s => τ (C.Y s)) hτY e
  unfold weightPart at h3
  rw [h3, MvPolynomial.map_monomial, MvPolynomial.bind₁_monomial]
  congr 1
  refine (Finset.prod_subset (Finset.subset_univ _) fun s _ hs => ?_).symm
  rw [Finsupp.notMem_support_iff.1 hs, pow_zero]

end Centre

end WeightPart

end LargeCharacteristic

end

import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall

open Filter Topology MvPolynomial

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_add_le_of_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma norm_sub_le_of_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le hx (by rwa [norm_neg])

lemma norm_mul_le_of_le {x y : F} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) (hr : 0 ≤ r) : ‖x * y‖ ≤ r * s := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) hr

lemma norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

lemma norm_sum_mul_le {m : ℕ} (ℓ : Fin m → F) {s : ℝ} (hs : 0 ≤ s) (h : ∀ a, ‖ℓ a‖ ≤ s) (Δ : Fin m → F) :
    ‖∑ a, ℓ a * Δ a‖ ≤ s * ‖Δ‖ :=
  norm_sum_le_of_le _ _ (mul_nonneg hs (norm_nonneg _)) fun a _ => norm_mul_le_of_le (h a) (norm_le_pi_norm Δ a) hs

lemma norm_apply_le {m : ℕ} (w : Fin m → F) (a : Fin m) : ‖w a‖ ≤ ‖w‖ := norm_le_pi_norm w a

def IsGoodOnBall {m : ℕ} (c : Fin m → F) (R : ℝ) (f : (Fin m → F) → F) (v : F) (ℓ : Fin m → F) : Prop :=
  ‖v‖ ≤ 1 ∧ (∀ a, ‖ℓ a‖ ≤ 1) ∧ (∀ w, ‖w - c‖ ≤ R → ‖f w - v‖ ≤ R) ∧
  ∀ w w', ‖w - c‖ ≤ R → ‖w' - c‖ ≤ R → ‖f w - f w' - ∑ a, ℓ a * (w a - w' a)‖ ≤ R * ‖w - w'‖

variable {m : ℕ} {c : Fin m → F} {R : ℝ}

lemma isGoodOnBall_const (hR0 : 0 ≤ R) (x : F) (hx : ‖x‖ ≤ 1) : IsGoodOnBall c R (fun _ => x) x 0 := by
  refine ⟨hx, fun _ => by simp, fun _ _ => by simpa using hR0, fun w w' _ _ => ?_⟩
  simp only [sub_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero]
  exact mul_nonneg hR0 (norm_nonneg _)

lemma isGoodOnBall_coord (hR0 : 0 ≤ R) (a : Fin m) (hc : ‖c a‖ ≤ 1) :
    IsGoodOnBall c R (fun w => w a) (c a) (fun b => if a = b then 1 else 0) := by
  refine ⟨hc, fun b => by dsimp only; split_ifs <;> simp, fun w hw => ?_, fun w w' _ _ => ?_⟩
  · have := norm_apply_le (w - c) a; simp only [Pi.sub_apply] at this; linarith
  · simp [Finset.sum_ite_eq]
    exact mul_nonneg hR0 (norm_nonneg _)

lemma isGoodOnBall_add {f g : (Fin m → F) → F} {v v' : F} {ℓ ℓ' : Fin m → F} (hf : IsGoodOnBall c R f v ℓ)
    (hg : IsGoodOnBall c R g v' ℓ') : IsGoodOnBall c R (fun w => f w + g w) (v + v') (fun a => ℓ a + ℓ' a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨k1, k2, k3, k4⟩ := hg
  refine ⟨norm_add_le_of_le h1 k1, fun a => norm_add_le_of_le (h2 a) (k2 a), fun w hw => ?_, fun w w' hw hw' => ?_⟩
  · have : f w + g w - (v + v') = (f w - v) + (g w - v') := by ring
    rw [this]; exact norm_add_le_of_le (h3 w hw) (k3 w hw)
  · have : f w + g w - (f w' + g w') - ∑ a, (ℓ a + ℓ' a) * (w a - w' a) =
        (f w - f w' - ∑ a, ℓ a * (w a - w' a)) + (g w - g w' - ∑ a, ℓ' a * (w a - w' a)) := by
      simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [this]; exact norm_add_le_of_le (h4 w w' hw hw') (k4 w w' hw hw')

lemma isGoodOnBall_mul (hR0 : 0 ≤ R) (hR1 : R ≤ 1) {f g : (Fin m → F) → F} {v v' : F} {ℓ ℓ' : Fin m → F}
    (hf : IsGoodOnBall c R f v ℓ) (hg : IsGoodOnBall c R g v' ℓ') :
    IsGoodOnBall c R (fun w => f w * g w) (v * v') (fun a => v * ℓ' a + v' * ℓ a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨k1, k2, k3, k4⟩ := hg
  have hfw : ∀ w, ‖w - c‖ ≤ R → ‖f w‖ ≤ 1 := fun w hw => by
    have : f w = (f w - v) + v := by ring
    rw [this]; exact norm_add_le_of_le ((h3 w hw).trans hR1) h1
  have hgw : ∀ w, ‖w - c‖ ≤ R → ‖g w‖ ≤ 1 := fun w hw => by
    have : g w = (g w - v') + v' := by ring
    rw [this]; exact norm_add_le_of_le ((k3 w hw).trans hR1) k1
  refine ⟨by simpa using norm_mul_le_of_le h1 k1 zero_le_one, fun a => norm_add_le_of_le (by simpa using norm_mul_le_of_le h1 (k2 a) zero_le_one)
    (by simpa using norm_mul_le_of_le k1 (h2 a) zero_le_one), fun w hw => ?_, fun w w' hw hw' => ?_⟩
  · have : f w * g w - v * v' = (f w - v) * g w + v * (g w - v') := by ring
    rw [this]
    exact norm_add_le_of_le (by simpa using norm_mul_le_of_le (h3 w hw) (hgw w hw) hR0) (by simpa using norm_mul_le_of_le h1 (k3 w hw) zero_le_one)
  · set S := ∑ a, ℓ' a * (w a - w' a)
    set T := ∑ a, ℓ a * (w a - w' a)
    have hs : ∑ a, (v * ℓ' a + v' * ℓ a) * (w a - w' a) = v * S + v' * T := by
      simp only [S, T, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [hs]
    have : f w * g w - f w' * g w' - (v * S + v' * T) = f w * (g w - g w' - S) + (f w - v) * S +
        g w' * (f w - f w' - T) + (g w' - v') * T := by ring
    rw [this]
    have hS : ‖S‖ ≤ ‖w - w'‖ := by simpa using norm_sum_mul_le ℓ' zero_le_one k2 (w - w')
    have hT : ‖T‖ ≤ ‖w - w'‖ := by simpa using norm_sum_mul_le ℓ zero_le_one h2 (w - w')
    refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_) ?_
    · simpa using norm_mul_le_of_le (hfw w hw) (k4 w w' hw hw') zero_le_one
    · exact norm_mul_le_of_le (h3 w hw) hS hR0
    · simpa using norm_mul_le_of_le (hgw w' hw') (h4 w w' hw hw') zero_le_one
    · exact norm_mul_le_of_le (k3 w' hw') hT hR0

lemma isGoodOnBall_sum (hR0 : 0 ≤ R) {ι : Type*} (s : Finset ι) (f : ι → (Fin m → F) → F) (v : ι → F)
    (ℓ : ι → Fin m → F) (h : ∀ i ∈ s, IsGoodOnBall c R (f i) (v i) (ℓ i)) :
    IsGoodOnBall c R (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, v i) (fun a => ∑ i ∈ s, ℓ i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isGoodOnBall_const hR0 0 (by simp)
  | insert j s hj ih =>
    have := isGoodOnBall_add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hj] using this

lemma eq_of_isGoodOnBall_of_zero (hR0 : 0 ≤ R) (hR1 : R < 1) (H : Fin m → (Fin m → F) → F) (vh : Fin m → F)
    (hg : ∀ j, IsGoodOnBall c R (H j) (vh j) (fun a => if j = a then 1 else 0)) (y y' : Fin m → F)
    (hy : ‖y - c‖ ≤ R) (hy' : ‖y' - c‖ ≤ R) (h0 : ∀ j, H j y = 0) (h0' : ∀ j, H j y' = 0) : y = y' := by
  have hb : ‖y - y'‖ ≤ R * ‖y - y'‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR0 (norm_nonneg _))).2 fun j => ?_
    have := (hg j).2.2.2 y y' hy hy'
    simp [h0, h0', Finset.sum_ite_eq] at this
    rw [Pi.sub_apply, norm_sub_rev]; exact this
  have : ‖y - y'‖ = 0 := by nlinarith [norm_nonneg (y - y')]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma exists_zero_of_isGoodOnBall [CompleteSpace F] (hR0 : 0 ≤ R) (hR1 : R < 1) (H : Fin m → (Fin m → F) → F) (vh : Fin m → F)
    (hg : ∀ j, IsGoodOnBall c R (H j) (vh j) (fun a => if j = a then 1 else 0)) (hv : ∀ j, ‖vh j‖ ≤ R) :
    ∃ y : Fin m → F, ‖y - c‖ ≤ R ∧ ∀ j, H j y = 0 := by
  let S := Metric.closedBall c R
  have hS : ∀ w : Fin m → F, w ∈ S ↔ ‖w - c‖ ≤ R := fun w => by simp [S, dist_eq_norm]
  let T : (Fin m → F) → (Fin m → F) := fun w j => w j - H j w
  have hT : ∀ w, ‖w - c‖ ≤ R → ‖T w - c‖ ≤ R := fun w hw => by
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_
    have e := (hg j).2.2.2 w c hw (by simpa using hR0)
    simp [Finset.sum_ite_eq] at e
    have hc : ‖H j c‖ ≤ R := by
      have := (hg j).2.2.1 c (by simpa using hR0)
      have h' : H j c = (H j c - vh j) + vh j := by ring
      rw [h']; exact norm_add_le_of_le this (hv j)
    have : T w j - c j = -(H j w - H j c - (w j - c j)) - H j c := by simp only [T]; ring
    rw [Pi.sub_apply, this]
    refine norm_sub_le_of_le ?_ hc
    rw [norm_neg]; exact e.trans (by nlinarith [norm_nonneg (w - c)])
  have hL : ∀ w w', ‖w - c‖ ≤ R → ‖w' - c‖ ≤ R → ‖T w - T w'‖ ≤ R * ‖w - w'‖ := fun w w' hw hw' => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR0 (norm_nonneg _))).2 fun j => ?_
    have e := (hg j).2.2.2 w w' hw hw'
    simp [Finset.sum_ite_eq] at e
    have : T w j - T w' j = -(H j w - H j w' - (w j - w' j)) := by simp only [T]; ring
    rw [Pi.sub_apply, this, norm_neg]; exact e
  have : CompleteSpace S := (Metric.isClosed_closedBall).completeSpace_coe
  let T' : S → S := fun w => ⟨T w, (hS _).2 (hT w ((hS _).1 w.2))⟩
  have hK : ContractingWith ⟨R, hR0⟩ T' := by
    refine ⟨by exact_mod_cast hR1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, dist_eq_norm, T']
    exact hL x y ((hS _).1 x.2) ((hS _).1 y.2)
  obtain ⟨y, hy, -⟩ := hK.exists_fixedPoint (⟨c, (hS c).2 (by simpa using hR0)⟩ : S) (edist_ne_top _ _)
  refine ⟨y, (hS _).1 y.2, fun j => ?_⟩
  have := congrArg (fun z : S => (z : Fin m → F) j) hy
  simp only [T', T] at this
  linear_combination -this

lemma mul_norm_mul_sub_mul_le_pow {R D : ℝ} (hR : 0 ≤ R) {p q : ℕ} {x x' y y' : F} (hx : ‖x‖ ≤ R ^ p) (hdx : R * ‖x - x'‖ ≤ R ^ p * D)
    (hy' : ‖y'‖ ≤ R ^ q) (hdy : R * ‖y - y'‖ ≤ R ^ q * D) : R * ‖x * y - x' * y'‖ ≤ R ^ (p + q) * D := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  have h1 : R * ‖x * (y - y')‖ ≤ R ^ (p + q) * D := by
    rw [norm_mul, pow_add]
    calc R * (‖x‖ * ‖y - y'‖) = ‖x‖ * (R * ‖y - y'‖) := by ring
      _ ≤ R ^ p * (R ^ q * D) := mul_le_mul hx hdy (by positivity) (by positivity)
      _ = _ := by ring
  have h2 : R * ‖(x - x') * y'‖ ≤ R ^ (p + q) * D := by
    rw [norm_mul, pow_add]
    calc R * (‖x - x'‖ * ‖y'‖) = (R * ‖x - x'‖) * ‖y'‖ := by ring
      _ ≤ (R ^ p * D) * R ^ q := mul_le_mul hdx hy' (norm_nonneg _) (le_trans (by positivity) hdx)
      _ = _ := by ring
  calc R * ‖x * (y - y') + (x - x') * y'‖ ≤ R * max ‖x * (y - y')‖ ‖(x - x') * y'‖ :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hR
    _ = max (R * ‖x * (y - y')‖) (R * ‖(x - x') * y'‖) := mul_max_of_nonneg _ _ hR
    _ ≤ _ := max_le h1 h2

lemma norm_pow_le_and_mul_norm_pow_sub_le {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) {x x' : F} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hd : ‖x - x'‖ ≤ D)
    (k : ℕ) : ‖x ^ k‖ ≤ R ^ k ∧ ‖x' ^ k‖ ≤ R ^ k ∧ R * ‖x ^ k - x' ^ k‖ ≤ R ^ k * D := by
  induction k with
  | zero => simpa using hD
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx' _
    · rw [pow_succ, pow_succ]
      exact mul_norm_mul_sub_mul_le_pow hR h1 h3 (by simpa using hx') (by simpa using mul_le_mul_of_nonneg_left hd hR)

lemma norm_prod_pow_le_and_mul_norm_sub_le {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) {n : ℕ} (x x' : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ R)
    (hx' : ∀ i, ‖x' i‖ ≤ R) (hd : ∀ i, ‖x i - x' i‖ ≤ D) (d : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, x i ^ d i‖ ≤ R ^ (∑ i ∈ s, d i) ∧ ‖∏ i ∈ s, x' i ^ d i‖ ≤ R ^ (∑ i ∈ s, d i) ∧
      R * ‖∏ i ∈ s, x i ^ d i - ∏ i ∈ s, x' i ^ d i‖ ≤ R ^ (∑ i ∈ s, d i) * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | insert j s hj ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k1, k2, k3⟩ := norm_pow_le_and_mul_norm_pow_sub_le hR hD (hx j) (hx' j) (hd j) (d j)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨?_, ?_, mul_norm_mul_sub_mul_le_pow hR k1 k3 h2 h3⟩
    · rw [norm_mul, pow_add]; exact mul_le_mul k1 h1 (norm_nonneg _) (by positivity)
    · rw [norm_mul, pow_add]; exact mul_le_mul k2 h2 (norm_nonneg _) (by positivity)

lemma exists_eq_single_of_sum_le_one {n : ℕ} (d : Fin n →₀ ℕ) (h0 : d ≠ 0) (h1 : ∑ i, d i ≤ 1) :
    ∃ i, d = Finsupp.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h; push Not at h; exact h0 (Finsupp.ext fun i => by simp [h i])
  have hle : ∀ j, j ≠ i → d i + d j ≤ 1 := fun j hj => by
    have := Finset.sum_le_sum_of_subset (f := fun k => d k) (Finset.subset_univ {i, j})
    rw [Finset.sum_pair (Ne.symm hj)] at this; omega
  have hi1 : d i ≤ 1 := le_trans (Finset.single_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) h1
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp; omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; have := hle j hj; omega

lemma norm_prod_pow_sub_sub_linear_le {R D : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hD : 0 ≤ D) {n : ℕ} (x x' : Fin n → F)
    (hx : ∀ i, ‖x i‖ ≤ R) (hx' : ∀ i, ‖x' i‖ ≤ R) (hd : ∀ i, ‖x i - x' i‖ ≤ D) (d : Fin n →₀ ℕ) :
    ‖∏ i, x i ^ d i - ∏ i, x' i ^ d i - ∑ i, if d = Finsupp.single i 1 then x i - x' i else 0‖ ≤ R * D := by
  classical
  by_cases hs : ∃ i, d = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hs
    have e1 : ∀ y : Fin n → F, ∏ j, y j ^ (Finsupp.single i 1 : Fin n →₀ ℕ) j = y i :=
      fun y => TaylorHom.monomialValue_single y i
    have e2 : (∑ j, if (Finsupp.single i 1 : Fin n →₀ ℕ) = Finsupp.single j 1 then x j - x' j else 0) =
        x i - x' i := by
      simp [Finsupp.single_left_inj one_ne_zero]
    rw [e1, e1, e2, sub_self, norm_zero]; positivity
  · have e2 : (∑ j, if d = Finsupp.single j 1 then x j - x' j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hs ⟨j, h⟩
    rw [e2, sub_zero]
    by_cases h0 : d = 0
    · subst h0; simp; positivity
    · have h2 : 2 ≤ ∑ i, d i := by
        by_contra h; push Not at h; exact hs (exists_eq_single_of_sum_le_one d h0 (by omega))
      have := (norm_prod_pow_le_and_mul_norm_sub_le hR.le hD x x' hx hx' hd d Finset.univ).2.2
      have h3 : R ^ (∑ i, d i) ≤ R ^ 2 := pow_le_pow_of_le_one hR.le hR1 h2
      have h4 : R * ‖∏ i, x i ^ d i - ∏ i, x' i ^ d i‖ ≤ R * (R * D) := by nlinarith
      exact le_of_mul_le_mul_left h4 hR

lemma isGoodOnBall_tsum_monomial [CompleteSpace F] (hR0 : 0 < R) (hR1 : R < 1) {n : ℕ} (arg : Fin n → Fin m)
    (a : (Fin n →₀ ℕ) → F) (ha : ∀ d, ‖a d‖ ≤ 1) (hc : ∀ i, ‖c (arg i)‖ ≤ R) :
    IsGoodOnBall c R (fun w => ∑' d, a d * ∏ i, w (arg i) ^ d i) (a 0)
      (fun b => ∑ i, if arg i = b then a (Finsupp.single i 1) else 0) := by
  classical
  have hσ : ∀ w : Fin m → F, ‖w - c‖ ≤ R → ∀ i, ‖w (arg i)‖ ≤ R := fun w hw i => by
    have : w (arg i) = (w - c) (arg i) + c (arg i) := by simp
    rw [this]; exact norm_add_le_of_le ((norm_apply_le _ _).trans hw) (hc i)
  have hb : ∀ w : Fin m → F, ‖w - c‖ ≤ R → ∀ d, ‖a d * ∏ i, w (arg i) ^ d i‖ ≤ R ^ (∑ b, d b) :=
    fun w hw d => by
      have := norm_mul_le_of_le (ha d) (TaylorHom.norm_monomialValue_le (fun i => w (arg i)) R (hσ w hw) d) zero_le_one
      rw [one_mul] at this; exact this
  have hsum : ∀ w : Fin m → F, ‖w - c‖ ≤ R → Summable fun d => a d * ∏ i, w (arg i) ^ d i := fun w hw => by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h1 : Tendsto (fun n : Fin n →₀ ℕ => R ^ (∑ b, n b)) cofinite (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp (TaylorHom.tendsto_sum_degree_cofinite_atTop n)
    exact squeeze_zero_norm (hb w hw) h1
  refine ⟨ha 0, fun b => norm_sum_le_of_le _ _ zero_le_one fun i _ => by split_ifs; exacts [ha _, by simp],
    fun w hw => ?_, fun w w' hw hw' => ?_⟩
  · have hs := ((hsum w hw).hasSum.sub (hasSum_ite_eq (0 : Fin n →₀ ℕ) (a 0))).tsum_eq
    rw [← hs]
    refine TaylorHom.norm_tsum_le_of_forall_le _ R hR0.le fun d => ?_
    by_cases h0 : d = 0
    · subst h0; simpa using hR0.le
    · rw [if_neg h0, sub_zero]
      refine (hb w hw d).trans (pow_le_of_le_one hR0.le hR1.le ?_)
      intro hz
      exact h0 (Finsupp.ext fun i => by
        have := (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_univ _); simpa using this)
  · set D := ‖w - w'‖
    have hD : 0 ≤ D := norm_nonneg _
    have hdσ : ∀ i, ‖w (arg i) - w' (arg i)‖ ≤ D := fun i => by
      have := norm_apply_le (w - w') (arg i); simpa using this
    let L : (Fin n →₀ ℕ) → F := fun d => ∑ i, if d = Finsupp.single i 1 then w (arg i) - w' (arg i) else 0
    have hA : (∑ b, (∑ i, if arg i = b then a (Finsupp.single i 1) else 0) * (w b - w' b)) =
        ∑ i, a (Finsupp.single i 1) * (w (arg i) - w' (arg i)) := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hB : HasSum (fun d => a d * L d) (∑ i, a (Finsupp.single i 1) * (w (arg i) - w' (arg i))) := by
      have := hasSum_sum (s := Finset.univ) (fun i _ => hasSum_ite_eq (Finsupp.single i 1 : Fin n →₀ ℕ)
        (a (Finsupp.single i 1) * (w (arg i) - w' (arg i))))
      convert this using 1
      funext d
      simp only [L, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · subst h; rfl
      · simp
    have hE := (((hsum w hw).hasSum.sub (hsum w' hw').hasSum).sub hB).tsum_eq
    rw [hA, ← hE]
    refine TaylorHom.norm_tsum_le_of_forall_le _ _ (mul_nonneg hR0.le hD) fun d => ?_
    have e : a d * ∏ i, w (arg i) ^ d i - a d * ∏ i, w' (arg i) ^ d i - a d * L d =
        a d * (∏ i, w (arg i) ^ d i - ∏ i, w' (arg i) ^ d i - L d) := by ring
    rw [e]
    have := norm_mul_le_of_le (ha d) (norm_prod_pow_sub_sub_linear_le hR0 hR1.le hD (fun i => w (arg i)) (fun i => w' (arg i)) (hσ w hw)
      (hσ w' hw') hdσ d) zero_le_one
    rw [one_mul] at this; exact this

lemma exists_half_le_lt_one_forall_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i < 1) :
    ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧ ∀ i, f i ≤ R := by
  classical
  have : ∀ s : Finset ι, ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧ ∀ i ∈ s, f i ≤ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1 / 2, le_rfl, by norm_num, by simp⟩
    | insert j s _ ih =>
      obtain ⟨R, h1, h2, h3⟩ := ih
      refine ⟨max R (f j), le_max_of_le_left h1, max_lt h2 (hf j), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 i hi)
  obtain ⟨R, h1, h2, h3⟩ := this Finset.univ
  exact ⟨R, h1, h2, fun i => h3 i (Finset.mem_univ _)⟩

lemma norm_det_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_le _ _ zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, M (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hp

lemma one_le_norm_of_norm_sub_one_lt_one {x : F} (h : ‖x - 1‖ < 1) : 1 ≤ ‖x‖ := by
  by_contra hx; push Not at hx
  have h1 : ‖(1 : F)‖ < 1 := by
    have e : (1 : F) = x + -(x - 1) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx (by rwa [norm_neg]))
  simp at h1

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def residuePoint (P : HenselianFunctions.ImplicitPresentation κ I) : Fin P.m ⊕ Fin P.r → A :=
  Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)

noncomputable def linearCoeff (P : HenselianFunctions.ImplicitPresentation κ I) (a : Fin P.m) (l : Fin P.r) : A :=
  ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0

noncomputable def residualDerivative (P : HenselianFunctions.ImplicitPresentation κ I) (a : Fin P.m) (Q : MvPolynomial (Fin P.m ⊕ Fin P.r) A) : A :=
  aeval (residuePoint P) (pderiv (Sum.inl a) Q) + ∑ l : Fin P.r, aeval (residuePoint P) (pderiv (Sum.inr l) Q) * linearCoeff P a l

lemma residualDerivative_add (P : HenselianFunctions.ImplicitPresentation κ I) (a : Fin P.m) (Q₁ Q₂ : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    residualDerivative P a (Q₁ + Q₂) = residualDerivative P a Q₁ + residualDerivative P a Q₂ := by
  simp only [residualDerivative, map_add, add_mul, Finset.sum_add_distrib]; ring

lemma residualDerivative_mul (P : HenselianFunctions.ImplicitPresentation κ I) (a : Fin P.m) (Q₁ Q₂ : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    residualDerivative P a (Q₁ * Q₂) = aeval (residuePoint P) Q₁ * residualDerivative P a Q₂ + aeval (residuePoint P) Q₂ * residualDerivative P a Q₁ := by
  simp only [residualDerivative, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, mul_assoc]
  ring

lemma residualDerivative_C (P : HenselianFunctions.ImplicitPresentation κ I) (a : Fin P.m) (x : A) : residualDerivative P a (C x) = 0 := by simp [residualDerivative]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma isGoodOnBall_eval₂_seriesValue (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (hπ : IsAdmissible I π) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (harg : ∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R) (Q : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    IsGoodOnBall (fun a => π (P.y₀ a)) R (fun w => eval₂ π (Sum.elim w (P.seriesValue π w)) Q) (π (aeval (residuePoint P) Q))
      (fun a => π (residualDerivative P a Q)) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C x =>
    have h := isGoodOnBall_const (c := fun a => π (P.y₀ a)) hR0.le (π x) (hπ.1 x)
    convert h using 1
    · funext w; simp
    · simp
    · funext a; simp [residualDerivative_C]
  | add p q hp hq =>
    have h := isGoodOnBall_add hp hq
    convert h using 1
    · funext w; simp
    · simp
    · funext a; simp [residualDerivative_add]
  | mul_X p n hp =>
    have hx : IsGoodOnBall (fun a => π (P.y₀ a)) R (fun w => Sum.elim w (P.seriesValue π w) n) (π (aeval (residuePoint P) (X n : MvPolynomial (Fin P.m ⊕ Fin P.r) A)))
        (fun a => π (residualDerivative P a (X n : MvPolynomial (Fin P.m ⊕ Fin P.r) A))) := by
      rcases n with b | l
      · have h := isGoodOnBall_coord (c := fun a => π (P.y₀ a)) hR0.le b (hπ.1 _)
        convert h using 1
        · funext w; simp
        · simp [residuePoint]
        · funext a; simp [residualDerivative, pderiv_X, Pi.single_apply]
      · have h := isGoodOnBall_tsum_monomial (c := fun a => π (P.y₀ a)) hR0 hR1 (P.arg l)
          (fun d => π (algebraMap κ A (P.φ l d))) (fun d => hπ.1 _) (harg l)
        convert h using 1
        · funext w; rfl
        · simp [residuePoint]
        · funext a; simp [residualDerivative, linearCoeff, pderiv_X, Pi.single_apply, map_sum, apply_ite]
    have h := isGoodOnBall_mul hR0.le hR1.le hp hx
    convert h using 1
    · funext w; simp
    · simp
    · funext a; simp [residualDerivative_mul]
end

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem existsUnique_isSolutionAt_of_isAdmissible (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (hπ : IsAdmissible I π) : ∃! y, P.IsSolutionAt π y := by
  classical
  set c : Fin P.m → F := fun a => π (P.y₀ a) with hc
  let M : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun j a => residualDerivative P a (P.G j)
  let J₀ : Matrix (Fin P.m) (Fin P.m) F := π.mapMatrix M
  obtain ⟨u, hu⟩ := P.hJ
  have hu' : u * M.det - 1 ∈ I := hu
  have hdet : J₀.det = π M.det := (RingHom.map_det π M).symm
  have hdet1 : 1 ≤ ‖J₀.det‖ := by
    have h1 := one_le_norm_of_norm_sub_one_lt_one (x := π u * π M.det) (by
      have := hπ.2 _ hu'; simpa using this)
    rw [norm_mul] at h1
    rw [hdet]; nlinarith [hπ.1 u, norm_nonneg (π M.det)]
  have hdet0 : J₀.det ≠ 0 := fun h => by rw [h, norm_zero] at hdet1; linarith
  have hunit : IsUnit J₀.det := isUnit_iff_ne_zero.2 hdet0
  set N := J₀⁻¹ with hN
  have hJ₀ : ∀ i j, ‖J₀ i j‖ ≤ 1 := fun i j => hπ.1 _
  have hNb : ∀ i j, ‖N i j‖ ≤ 1 := fun i j => by
    rw [hN, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
      Matrix.adjugate_apply]
    have h2 : ‖(J₀.updateRow j (Pi.single i 1)).det‖ ≤ 1 := norm_det_le_one _ fun a b => by
      rw [Matrix.updateRow_apply]; split_ifs
      · rw [Pi.single_apply]; split_ifs <;> simp
      · exact hJ₀ a b
    calc ‖J₀.det‖⁻¹ * ‖(J₀.updateRow j (Pi.single i 1)).det‖ ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ hdet1) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let Hk : Fin P.m → (Fin P.m → F) → F := fun k w => eval₂ π (Sum.elim w (P.seriesValue π w)) (P.G k)
  let Hh : Fin P.m → (Fin P.m → F) → F := fun j w => ∑ k, N j k * Hk k w
  let vh : Fin P.m → F := fun j => ∑ k, N j k * π (aeval (residuePoint P) (P.G k))
  have key : ∀ R : ℝ, 0 < R → R < 1 → (∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R) →
      (∀ k, ‖π (aeval (residuePoint P) (P.G k))‖ ≤ R) →
      (∀ j, IsGoodOnBall c R (Hh j) (vh j) (fun a => if j = a then 1 else 0)) ∧ ∀ j, ‖vh j‖ ≤ R := by
    intro R hR0 hR1 harg hval
    refine ⟨fun j => ?_, fun j => norm_sum_le_of_le _ _ hR0.le fun k _ => by simpa using norm_mul_le_of_le (hNb j k) (hval k) zero_le_one⟩
    have h := isGoodOnBall_sum hR0.le Finset.univ (fun k w => N j k * Hk k w) (fun k => N j k * π (aeval (residuePoint P) (P.G k)))
      (fun k a => N j k * π (residualDerivative P a (P.G k)) + π (aeval (residuePoint P) (P.G k)) * 0) fun k _ =>
        isGoodOnBall_mul hR0.le hR1.le (isGoodOnBall_const hR0.le (N j k) (hNb j k)) (isGoodOnBall_eval₂_seriesValue P π hπ hR0 hR1 harg (P.G k))
    convert h using 1
    funext a
    have := congrFun (congrFun (Matrix.nonsing_inv_mul J₀ hunit) j) a
    rw [← hN, Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    simp [J₀, M]
  have hzero : ∀ y, (∀ j, Hh j y = 0) ↔ ∀ k, Hk k y = 0 := fun y => by
    constructor
    · intro h
      have e : (fun k => Hk k y) = J₀.mulVec (N.mulVec fun k => Hk k y) := by
        rw [Matrix.mulVec_mulVec, hN, Matrix.mul_nonsing_inv J₀ hunit, Matrix.one_mulVec]
      have e2 : N.mulVec (fun k => Hk k y) = 0 := funext fun j => h j
      intro k
      have := congrFun e k
      rw [e2, Matrix.mulVec_zero] at this
      exact this
    · intro h j; simp [Hh, h]
  obtain ⟨R₀, hR₀a, hR₀b, hR₀c⟩ := exists_half_le_lt_one_forall_le
    (fun s : (Σ l : Fin P.r, Fin (P.n l)) ⊕ Fin P.m => Sum.elim (fun li : (Σ l : Fin P.r, Fin (P.n l)) => ‖π (P.y₀ (P.arg li.1 li.2))‖)
      (fun k => ‖π (aeval (residuePoint P) (P.G k))‖) s)
    (fun s => by
      rcases s with ⟨l, i⟩ | k
      · exact hπ.2 _ (P.harg l i)
      · exact hπ.2 _ (P.hG k))
  have harg : ∀ R, R₀ ≤ R → ∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R := fun R h l i =>
    (hR₀c (Sum.inl ⟨l, i⟩)).trans h
  have hval : ∀ R, R₀ ≤ R → ∀ k, ‖π (aeval (residuePoint P) (P.G k))‖ ≤ R := fun R h k =>
    (hR₀c (Sum.inr k)).trans h
  have hpos : 0 < R₀ := by linarith
  obtain ⟨hg0, hv0⟩ := key R₀ hpos hR₀b (harg R₀ le_rfl) (hval R₀ le_rfl)
  obtain ⟨y, hy, hy0⟩ := exists_zero_of_isGoodOnBall hpos.le hR₀b Hh vh hg0 hv0
  have hsol : ∀ z : Fin P.m → F, P.IsSolutionAt π z ↔ (∀ k, Hk k z = 0) ∧ ‖z - c‖ < 1 := fun z => by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (pi_norm_lt_iff one_pos).2 fun a => by simpa using h2 a⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a => by
        have := (norm_apply_le (z - c) a).trans_lt h2; simpa [hc] using this⟩
  refine ⟨y, (hsol y).2 ⟨(hzero y).1 hy0, lt_of_le_of_lt hy hR₀b⟩, fun y' hy' => ?_⟩
  obtain ⟨h1, h2⟩ := (hsol y').1 hy'
  set R := max R₀ ‖y' - c‖
  have hR1 : R < 1 := max_lt hR₀b h2
  have hRR : R₀ ≤ R := le_max_left _ _
  obtain ⟨hg, -⟩ := key R (lt_of_lt_of_le hpos hRR) hR1 (harg R hRR) (hval R hRR)
  exact eq_of_isGoodOnBall_of_zero (lt_of_lt_of_le hpos hRR).le hR1 Hh vh hg y' y (le_max_right _ _) (hy.trans hRR)
    ((hzero y').2 h1) hy0
end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall

theorem Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.forallCompleteAlgClosed_existsUniqueSolution (κ : Type u) [Field κ] :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ (fun A _ _ F _ I => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ExistsUniqueSolution κ I (F := F)) := by
  intro _ _ _ F _ _ _ _ I P π hπ
  exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ

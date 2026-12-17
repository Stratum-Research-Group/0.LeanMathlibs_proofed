import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
open MvPolynomial Filter Topology Matrix

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

section
variable {C : Type*} [CommRing C] (J : Ideal C)

theorem smodEq_pow_smul_top_iff_sub_mem (n : ℕ) (x y : C) :
    x ≡ y [SMOD (J ^ n • ⊤ : Submodule C C)] ↔ x - y ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem eq_of_forall_sub_mem_pow [IsHausdorff J C] (x y : C) (h : ∀ n : ℕ, x - y ∈ J ^ n) : x = y := by
  have : x - y = 0 := IsHausdorff.haus' (I := J) (x - y) (fun n => by
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]; exact h n)
  exact sub_eq_zero.mp this

theorem exists_sub_mem_pow_of_cauchy [IsPrecomplete J C] (s : ℕ → C) (hs : ∀ a b, a ≤ b → s b - s a ∈ J ^ a) :
    ∃ L, ∀ n, s n - L ∈ J ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) s (fun {a b} hab => by
      rw [smodEq_pow_smul_top_iff_sub_mem, ← neg_sub, neg_mem_iff]; exact hs a b hab)
  exact ⟨L, fun n => (smodEq_pow_smul_top_iff_sub_mem J n _ _).mp (hL n)⟩

theorem exists_eq_apply_of_contraction [IsAdicComplete J C] {m : ℕ} (T : (Fin m → C) → (Fin m → C))
    (hmaps : ∀ w, (∀ i, w i ∈ J) → ∀ i, T w i ∈ J)
    (hcontr : ∀ (n : ℕ) w w', (∀ i, w i ∈ J) → (∀ i, w' i ∈ J) →
      (∀ i, w i - w' i ∈ J ^ n) → ∀ i, T w i - T w' i ∈ J ^ (n + 1)) :
    ∃ w : Fin m → C, (∀ i, w i ∈ J) ∧ T w = w := by
  let f : ℕ → (Fin m → C) := fun k => T^[k] 0
  have hfs : ∀ k, f (k + 1) = T (f k) := fun k => Function.iterate_succ_apply' T k 0
  have hfI : ∀ k i, f k i ∈ J := by
    intro k
    induction k with
    | zero => intro i; exact J.zero_mem
    | succ k ih => intro i; rw [hfs]; exact hmaps _ ih i
  have hstep : ∀ k i, f (k + 1) i - f k i ∈ J ^ k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have := hcontr k _ _ (hfI (k + 1)) (hfI k) ih i
      rwa [← hfs k, ← hfs (k + 1)] at this
  have hcauchy : ∀ a b, a ≤ b → ∀ i, f b i - f a i ∈ J ^ a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro i; simp
    | succ b hab ih =>
      intro i
      have : f (b + 1) i - f a i = (f (b + 1) i - f b i) + (f b i - f a i) := by ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right hab (hstep b i)) (ih i)
  have hlim : ∀ i, ∃ L : C, ∀ n, f n i - L ∈ J ^ n := fun i =>
    exists_sub_mem_pow_of_cauchy J (fun k => f k i) (fun a b hab => hcauchy a b hab i)
  choose L hL using hlim
  have hLf : ∀ n i, L i - f n i ∈ J ^ n := fun n i => by
    rw [← neg_sub, neg_mem_iff]; exact hL i n
  have hLI : ∀ i, L i ∈ J := by
    intro i
    have h1 := hLf 1 i
    rw [pow_one] at h1
    have : L i = (L i - f 1 i) + f 1 i := by ring
    rw [this]; exact add_mem h1 (hfI 1 i)
  refine ⟨L, hLI, ?_⟩
  funext i
  apply eq_of_forall_sub_mem_pow J
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have : T L i - L i = (T L i - T (f n) i) - (L i - f (n + 1) i) := by rw [hfs]; ring
    rw [this]
    exact sub_mem (hcontr n _ _ hLI (hfI n) (hLf n) i) (hLf (n + 1) i)

lemma mulVec_apply_mem {m : ℕ} (K : Ideal C) (M : Matrix (Fin m) (Fin m) C) (v : Fin m → C)
    (hv : ∀ k, v k ∈ K) (i : Fin m) : (M *ᵥ v) i ∈ K := by
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)

theorem exists_eq_zero_of_newton_estimate [IsAdicComplete J C] {m : ℕ} (H : (Fin m → C) → (Fin m → C))
    (M : Matrix (Fin m) (Fin m) C) (u : C) (hu : u * M.det - 1 ∈ J)
    (h0 : ∀ i, H 0 i ∈ J)
    (hE : ∀ (n : ℕ) w w', (∀ i, w i ∈ J) → (∀ i, w' i ∈ J) → (∀ i, w i - w' i ∈ J ^ n) →
      ∀ i, (H w i - (M *ᵥ w) i) - (H w' i - (M *ᵥ w') i) ∈ J ^ (n + 1)) :
    ∃ w : Fin m → C, (∀ i, w i ∈ J) ∧ H w = 0 := by
  have hdet : IsUnit M.det := by
    have := (Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot (I := J) hu)) 1
    simp only [mul_one, sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_right this
  let E : (Fin m → C) → (Fin m → C) := fun w i => H w i - (M *ᵥ w) i
  let T : (Fin m → C) → (Fin m → C) := fun w => -(M⁻¹ *ᵥ E w)
  have hEJ : ∀ w, (∀ i, w i ∈ J) → ∀ i, E w i ∈ J := by
    intro w hw i
    have h := hE 0 w 0 hw (fun _ => J.zero_mem) (fun _ => by simp) i
    rw [zero_add, pow_one] at h
    have e : E w i = (H w i - (M *ᵥ w) i - (H 0 i - (M *ᵥ 0) i)) + H 0 i := by
      simp [E]
    rw [e]; exact add_mem h (h0 i)
  obtain ⟨w, hwJ, hTw⟩ := exists_eq_apply_of_contraction J T
    (fun w hw i => by
      simp only [T, Pi.neg_apply]; exact neg_mem (mulVec_apply_mem _ _ _ (hEJ w hw) i))
    (fun n w w' hw hw' hd i => by
      have e : T w i - T w' i = -((M⁻¹ *ᵥ (E w - E w')) i) := by
        simp only [T, Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
      rw [e]
      exact neg_mem (mulVec_apply_mem _ _ _ (fun k => by simpa [E] using hE n w w' hw hw' hd k) i))
  refine ⟨w, hwJ, ?_⟩
  have h1 : M *ᵥ T w = M *ᵥ w := by rw [hTw]
  simp only [T, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec] at h1
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.neg_apply, E] at h2
  simp only [Pi.zero_apply]
  linear_combination -h2

def monomialEval {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) : C := ∏ i, x i ^ d i

def exponentDegree {k : ℕ} (d : Fin k →₀ ℕ) : ℕ := ∑ i, d i

omit [CommRing C] in
lemma exponentDegree_add_single {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) :
    exponentDegree (d + Finsupp.single i 1) = exponentDegree d + 1 := by
  simp [exponentDegree, Finset.sum_add_distrib, Finsupp.single_apply]

omit [CommRing C] in
lemma eq_zero_of_exponentDegree_eq_zero {k : ℕ} {d : Fin k →₀ ℕ} (h : exponentDegree d = 0) : d = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

omit [CommRing C] in
lemma apply_le_exponentDegree {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) : d i ≤ exponentDegree d :=
  Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit [CommRing C] in
lemma exists_eq_add_single_of_exponentDegree_eq_succ {k : ℕ} (d : Fin k →₀ ℕ) (s : ℕ) (h : exponentDegree d = s + 1) :
    ∃ i d', d = d' + Finsupp.single i 1 ∧ exponentDegree d' = s := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra hc
    push_neg at hc
    have : exponentDegree d = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hc i)
    omega
  have hd : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  refine ⟨i, d - Finsupp.single i 1, hd, ?_⟩
  have := exponentDegree_add_single (d - Finsupp.single i 1) i
  rw [← hd] at this
  omega

lemma monomialEval_add_single {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) (i : Fin k) :
    monomialEval x (d + Finsupp.single i 1) = monomialEval x d * x i := by
  unfold monomialEval
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
  · simp

lemma monomialEval_zero {k : ℕ} (x : Fin k → C) : monomialEval x 0 = 1 := by simp [monomialEval]

lemma monomialEval_mem_pow_exponentDegree {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) : monomialEval x d ∈ J ^ exponentDegree d := by
  unfold monomialEval exponentDegree
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

lemma monomialEval_sub_mem_pow {k : ℕ} (x x' : Fin k → C) (hx : ∀ i, x i ∈ J) (hx' : ∀ i, x' i ∈ J) (n : ℕ)
    (hd : ∀ i, x i - x' i ∈ J ^ n) :
    ∀ s (d : Fin k →₀ ℕ), exponentDegree d = s + 1 → monomialEval x d - monomialEval x' d ∈ J ^ (n + s) := by
  intro s
  induction s with
  | zero =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_exponentDegree_eq_succ d 0 hd1
    obtain rfl := eq_zero_of_exponentDegree_eq_zero h0
    rw [monomialEval_add_single, monomialEval_add_single, monomialEval_zero, monomialEval_zero, one_mul, one_mul]
    simpa using hd i
  | succ s ih =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_exponentDegree_eq_succ d _ hd1
    rw [monomialEval_add_single, monomialEval_add_single]
    have e : monomialEval x d' * x i - monomialEval x' d' * x' i = (monomialEval x d' - monomialEval x' d') * x i + monomialEval x' d' * (x i - x' i) := by
      ring
    rw [e]
    refine add_mem ?_ ?_
    · rw [show n + (s + 1) = (n + s) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (ih d' h0) (by simpa using hx i)
    · rw [show n + (s + 1) = (s + 1) + n by omega, pow_add]
      exact Ideal.mul_mem_mul (h0 ▸ monomialEval_mem_pow_exponentDegree J x' hx' d') (hd i)

noncomputable def constFinsupp {k : ℕ} (N : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

omit [CommRing C] in
lemma mem_Iic_constFinsupp_iff {k : ℕ} (N : ℕ) (d : Fin k →₀ ℕ) : d ∈ Finset.Iic (constFinsupp N) ↔ ∀ i, d i ≤ N := by
  rw [Finset.mem_Iic, Finsupp.le_def]; simp [constFinsupp]

noncomputable def boxPartialSum {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (N : ℕ) : C :=
  ∑ d ∈ Finset.Iic (constFinsupp N), c d * monomialEval x d

lemma boxPartialSum_sub_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    ∀ a b, a ≤ b → boxPartialSum c x b - boxPartialSum c x a ∈ J ^ a := by
  intro a b hab
  have hsub : Finset.Iic (constFinsupp (k := k) a) ⊆ Finset.Iic (constFinsupp b) := by
    intro d hd; rw [mem_Iic_constFinsupp_iff] at hd ⊢; exact fun i => (hd i).trans hab
  unfold boxPartialSum
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  simp only [Finset.mem_sdiff, mem_Iic_constFinsupp_iff] at hd
  obtain ⟨i, hi⟩ : ∃ i, a < d i := by
    by_contra hc; push_neg at hc; exact hd.2 hc
  exact Ideal.pow_le_pow_right (by have := apply_le_exponentDegree d i; omega) (monomialEval_mem_pow_exponentDegree J x hx d)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

lemma exponentDegree_single {k : ℕ} (i : Fin k) : exponentDegree (Finsupp.single i 1) = 1 := by
  have := exponentDegree_add_single (0 : Fin k →₀ ℕ) i
  rwa [zero_add, show exponentDegree (0 : Fin k →₀ ℕ) = 0 by simp [exponentDegree]] at this

section
variable {C : Type*} [CommRing C] (J : Ideal C) [IsPrecomplete J C]

open Classical in
noncomputable def seriesEval {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) : C :=
  if h : ∀ i, x i ∈ J then Classical.choose (exists_sub_mem_pow_of_cauchy J (fun N => boxPartialSum c x N) (boxPartialSum_sub_mem_pow J c x h))
  else 0

lemma boxPartialSum_sub_seriesEval_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (h : ∀ i, x i ∈ J) (N : ℕ) :
    boxPartialSum c x N - seriesEval J c x ∈ J ^ N := by
  unfold seriesEval; rw [dif_pos h]
  exact Classical.choose_spec (exists_sub_mem_pow_of_cauchy J (fun N => boxPartialSum c x N) (boxPartialSum_sub_mem_pow J c x h)) N

omit [IsPrecomplete J C] in
lemma monomialEval_mem_of_ne_zero {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) (hd : d ≠ 0) :
    monomialEval x d ∈ J := by
  have h1 : 1 ≤ exponentDegree d := by
    by_contra hc; exact hd (eq_zero_of_exponentDegree_eq_zero (by omega))
  simpa using Ideal.pow_le_pow_right h1 (monomialEval_mem_pow_exponentDegree J x hx d)

lemma seriesEval_sub_const_mem {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    seriesEval J c x - c 0 ∈ J := by
  have h0 : (0 : Fin k →₀ ℕ) ∈ Finset.Iic (constFinsupp 1) := by rw [mem_Iic_constFinsupp_iff]; intro i; simp
  have h1 : boxPartialSum c x 1 - c 0 ∈ J := by
    unfold boxPartialSum
    rw [← Finset.add_sum_erase _ _ h0, monomialEval_zero, mul_one, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ (monomialEval_mem_of_ne_zero J x hx d ?_)
    exact Finset.ne_of_mem_erase hd
  have h2 := boxPartialSum_sub_seriesEval_mem_pow J c x hx 1
  rw [pow_one] at h2
  have e : seriesEval J c x - c 0 = (boxPartialSum c x 1 - c 0) - (boxPartialSum c x 1 - seriesEval J c x) := by ring
  rw [e]; exact sub_mem h1 h2

omit [IsPrecomplete J C] in
lemma boxPartialSum_sub_sub_linear_mem_pow_succ {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n N : ℕ) (hN : 1 ≤ N) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    boxPartialSum c x N - boxPartialSum c x' N - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  classical
  let ℓ : (Fin k →₀ ℕ) → C := fun d => ∑ i, if d = Finsupp.single i 1 then x i - x' i else 0
  have hs : ∑ i, c (Finsupp.single i 1) * (x i - x' i) = ∑ d ∈ Finset.Iic (constFinsupp N), c d * ℓ d := by
    simp only [ℓ, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq', if_pos]
    rw [mem_Iic_constFinsupp_iff]; intro j; simp only [Finsupp.single_apply]; split_ifs <;> omega
  rw [hs]
  unfold boxPartialSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  rcases hdeg : exponentDegree d with _ | _ | s
  · obtain rfl := eq_zero_of_exponentDegree_eq_zero hdeg
    have : ∀ i, ¬ ((0 : Fin k →₀ ℕ) = Finsupp.single i 1) := fun i h => by
      have := congrArg (fun f => f i) h; simp at this
    simp [ℓ, this, monomialEval_zero]
  · obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_exponentDegree_eq_succ d 0 hdeg
    obtain rfl := eq_zero_of_exponentDegree_eq_zero h0
    have hl : ℓ (0 + Finsupp.single i 1) = x i - x' i := by
      simp only [ℓ, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [if_neg]; intro h
        exact hj ((Finsupp.single_left_inj one_ne_zero).mp h).symm
      · simp
    rw [hl, monomialEval_add_single, monomialEval_add_single, monomialEval_zero, monomialEval_zero, one_mul, one_mul, sub_self]
    exact Ideal.zero_mem _
  · have hl : ℓ d = 0 := by
      refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
      have := exponentDegree_single i; rw [← h] at this; omega
    rw [hl, sub_zero]
    exact Ideal.pow_le_pow_right (by omega) (monomialEval_sub_mem_pow J x x' hx hx' n hd (s + 1) d hdeg)

lemma seriesEval_sub_sub_linear_mem_pow_succ {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n : ℕ) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    seriesEval J c x - seriesEval J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  have h1 := boxPartialSum_sub_sub_linear_mem_pow_succ J c x x' hx hx' n (n + 1) (by omega) hd
  have h2 := boxPartialSum_sub_seriesEval_mem_pow J c x hx (n + 1)
  have h3 := boxPartialSum_sub_seriesEval_mem_pow J c x' hx' (n + 1)
  have e : seriesEval J c x - seriesEval J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) =
      (boxPartialSum c x (n + 1) - boxPartialSum c x' (n + 1) - ∑ i, c (Finsupp.single i 1) * (x i - x' i))
        - (boxPartialSum c x (n + 1) - seriesEval J c x) + (boxPartialSum c x' (n + 1) - seriesEval J c x') := by ring
  rw [e]; exact add_mem (sub_mem h1 h2) h3

lemma map_seriesEval_eq_tsum {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {k : ℕ}
    (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J)
    (ρ : C →+* F) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (hb : ∀ n : ℕ, ∀ y ∈ J ^ n, ‖ρ y‖ ≤ θ ^ n) :
    ρ (seriesEval J c x) = ∑' d, ρ (c d) * ∏ i, ρ (x i) ^ d i := by
  set g : (Fin k →₀ ℕ) → F := fun d => ρ (c d) * ∏ i, ρ (x i) ^ d i with hg
  have hgd : ∀ d, g d = ρ (c d * monomialEval x d) := fun d => by simp [g, monomialEval, map_prod, map_pow]
  have hnorm : ∀ d, ‖g d‖ ≤ θ ^ (∑ i, d i) := by
    intro d
    rw [hgd, map_mul, norm_mul]
    have hc : ‖ρ (c d)‖ ≤ 1 := by simpa using hb 0 (c d) (by simp)
    calc ‖ρ (c d)‖ * ‖ρ (monomialEval x d)‖ ≤ 1 * θ ^ (∑ i, d i) :=
          mul_le_mul hc (hb _ _ (monomialEval_mem_pow_exponentDegree J x hx d)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : Summable g := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.tendsto_sum_degree_cofinite_atTop k)
    exact squeeze_zero_norm hnorm h
  have hmono : Monotone (fun N : ℕ => Finset.Iic (constFinsupp (k := k) N)) := by
    intro a b hab d hd
    rw [mem_Iic_constFinsupp_iff] at hd ⊢; exact fun i => (hd i).trans hab
  have hcov : ∀ d : Fin k →₀ ℕ, ∃ N, d ∈ Finset.Iic (constFinsupp N) :=
    fun d => ⟨exponentDegree d, (mem_Iic_constFinsupp_iff _ d).mpr (apply_le_exponentDegree d)⟩
  have ht1 : Tendsto (fun N => ∑ d ∈ Finset.Iic (constFinsupp (k := k) N), g d) atTop (𝓝 (∑' d, g d)) :=
    hsum.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hcov)
  have ht2 : Tendsto (fun N => ∑ d ∈ Finset.Iic (constFinsupp (k := k) N), g d) atTop (𝓝 (ρ (seriesEval J c x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    have e : ∑ d ∈ Finset.Iic (constFinsupp (k := k) N), g d - ρ (seriesEval J c x) = ρ (boxPartialSum c x N - seriesEval J c x) := by
      simp only [hgd, boxPartialSum, map_sub, map_sum]
    rw [e]; exact hb N _ (boxPartialSum_sub_seriesEval_mem_pow J c x hx N)
  exact tendsto_nhds_unique ht2 ht1

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

section
variable {C : Type*} [CommRing C] (J : Ideal C) {σ : Type*} [Fintype σ] [DecidableEq σ]
  {R : Type*} [CommRing R] (f : R →+* C) (b : σ → C)

def HasLinearTaylorEstimate (P : MvPolynomial σ R) : Prop := ∀ (n : ℕ) (δ δ' : σ → C), (∀ v, δ v ∈ J) → (∀ v, δ' v ∈ J) →
  (∀ v, δ v - δ' v ∈ J ^ n) →
  eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ (n + 1)

variable {J f b}

lemma HasLinearTaylorEstimate.eval₂_add_sub_eval₂_add_mem_pow {P : MvPolynomial σ R} (h : HasLinearTaylorEstimate J f b P) (n : ℕ) (δ δ' : σ → C) (hδ : ∀ v, δ v ∈ J)
    (hδ' : ∀ v, δ' v ∈ J) (hd : ∀ v, δ v - δ' v ∈ J ^ n) :
    eval₂ f (b + δ) P - eval₂ f (b + δ') P ∈ J ^ n := by
  have h1 := h n δ δ' hδ hδ' hd
  have h2 : ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ n :=
    Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)
  have e : eval₂ f (b + δ) P - eval₂ f (b + δ') P =
      (eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v)) +
        ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) := by ring
  rw [e]; exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) h1) h2

lemma HasLinearTaylorEstimate.eval₂_add_sub_eval₂_mem {P : MvPolynomial σ R} (h : HasLinearTaylorEstimate J f b P) (δ : σ → C) (hδ : ∀ v, δ v ∈ J) :
    eval₂ f (b + δ) P - eval₂ f b P ∈ J := by
  have := h.eval₂_add_sub_eval₂_add_mem_pow 1 δ 0 hδ (fun _ => J.zero_mem) (fun v => by simpa using hδ v)
  simpa using this

lemma mul_sub_mul_sub_linear_mem_pow_succ {p p' p0 q q' q0 dP dQ : C} (n : ℕ) (eP : p - p' - dP ∈ J ^ (n + 1))
    (eQ : q - q' - dQ ∈ J ^ (n + 1)) (hdP : dP ∈ J ^ n) (cQ : q - q0 ∈ J) (cP : p' - p0 ∈ J)
    (lQ : q - q' ∈ J ^ n) : p * q - p' * q' - (q0 * dP + p0 * dQ) ∈ J ^ (n + 1) := by
  have e2 : p * q - p' * q' - (q0 * dP + p0 * dQ) = (p - p' - dP) * q + dP * (q - q0) +
      (p' - p0) * (q - q') + p0 * (q - q' - dQ) := by ring
  rw [e2]
  refine add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ eP) ?_) ?_) (Ideal.mul_mem_left _ _ eQ)
  · rw [pow_succ]; exact Ideal.mul_mem_mul hdP cQ
  · rw [pow_succ']; exact Ideal.mul_mem_mul cP lQ

lemma hasLinearTaylorEstimate_mul {P Q : MvPolynomial σ R} (hP : HasLinearTaylorEstimate J f b P) (hQ : HasLinearTaylorEstimate J f b Q) : HasLinearTaylorEstimate J f b (P * Q) := by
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
  exact mul_sub_mul_sub_linear_mem_pow_succ n (hP n δ δ' hδ hδ' hd) (hQ n δ δ' hδ hδ' hd)
    (Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)) cQ cP lQ

lemma hasLinearTaylorEstimate_X (w : σ) : HasLinearTaylorEstimate J f b (X w) := by
  intro n δ δ' _ _ _
  have : ∑ v, eval₂ f b (pderiv v (X w : MvPolynomial σ R)) * (δ v - δ' v) = δ w - δ' w := by
    rw [Finset.sum_eq_single w]
    · simp [pderiv_X]
    · intro j _ hj; simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [this, eval₂_X, eval₂_X]
  convert (J ^ (n + 1)).zero_mem using 1
  simp only [Pi.add_apply]; ring

lemma hasLinearTaylorEstimate (P : MvPolynomial σ R) : HasLinearTaylorEstimate J f b P := by
  induction P using MvPolynomial.induction_on with
  | C a => intro n δ δ' _ _ _; simp [pderiv_C]
  | add p q hp hq =>
    intro n δ δ' hδ hδ' hd
    have := add_mem (hp n δ δ' hδ hδ' hd) (hq n δ δ' hδ hδ' hd)
    convert this using 1
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p w hp => exact hasLinearTaylorEstimate_mul hp (hasLinearTaylorEstimate_X w)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

universe u

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
  {C : Type*} [CommRing C] (J : Ideal C) (ι : A →+* C)

def seriesCoeff (P : ImplicitPresentation κ I) (l : Fin P.r) : (Fin (P.n l) →₀ ℕ) → C := fun d => ι (algebraMap κ A (P.φ l d))

noncomputable def valuesWithPlaceholders [IsPrecomplete J C] (P : ImplicitPresentation κ I) (y : Fin P.m → C) : Fin P.m ⊕ Fin P.r → C :=
  Sum.elim y fun l => seriesEval J (seriesCoeff ι P l) (fun i => y (P.arg l i))

theorem exists_solution_equations_of_isAdicComplete [IsAdicComplete J C] (hι : ∀ a ∈ I, ι a ∈ J) (P : ImplicitPresentation κ I) :
    ∃ y : Fin P.m → C, (∀ a, y a - ι (P.y₀ a) ∈ J) ∧ ∀ j, eval₂ ι (valuesWithPlaceholders J ι P y) (P.G j) = 0 := by
  classical
  obtain ⟨u, hu⟩ := P.hJ
  set bA : Fin P.m ⊕ Fin P.r → A := Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) with hbA
  set b : Fin P.m ⊕ Fin P.r → C := ι ∘ bA with hb
  have hev : ∀ p : MvPolynomial (Fin P.m ⊕ Fin P.r) A, ι (aeval bA p) = eval₂ ι b p := by
    intro p; rw [aeval_def, eval₂_comp_left]; simp [hb]
  set x : (Fin P.m → C) → ∀ l, Fin (P.n l) → C :=
    fun w l i => ι (P.y₀ (P.arg l i)) + w (P.arg l i) with hxdef
  set δ : (Fin P.m → C) → Fin P.m ⊕ Fin P.r → C :=
    fun w => Sum.elim w fun l => seriesEval J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 with hδdef
  have hx : ∀ w, (∀ a, w a ∈ J) → ∀ l i, x w l i ∈ J :=
    fun w hw l i => add_mem (hι _ (P.harg l i)) (hw _)
  have hδ : ∀ w, (∀ a, w a ∈ J) → ∀ v, δ w v ∈ J := by
    intro w hw v
    cases v with
    | inl a => exact hw a
    | inr l => exact seriesEval_sub_const_mem J _ _ (hx w hw l)
  have hvals : ∀ w, valuesWithPlaceholders J ι P (fun a => ι (P.y₀ a) + w a) = b + δ w := by
    intro w; funext v
    cases v with
    | inl a => simp [valuesWithPlaceholders, hb, hδdef, hbA]
    | inr l => simp [valuesWithPlaceholders, hb, hδdef, hbA, seriesCoeff, hxdef]
  set M0 : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun (j a : Fin P.m) =>
      aeval bA (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval bA (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0
    with hM0
  obtain ⟨w, hwJ, hHw⟩ := exists_eq_zero_of_newton_estimate J (fun w j => eval₂ ι (b + δ w) (P.G j)) (ι.mapMatrix M0) (ι u)
    (by
      have : ι (u * M0.det - 1) ∈ J := hι _ hu
      rwa [map_sub, map_mul, map_one, RingHom.map_det] at this)
    (by
      intro j
      have h1 := (hasLinearTaylorEstimate (J := J) (f := ι) (b := b) (P.G j)).eval₂_add_sub_eval₂_mem (δ 0) (hδ 0 fun _ => J.zero_mem)
      have h2 : eval₂ ι b (P.G j) ∈ J := by rw [← hev]; exact hι _ (P.hG j)
      have e : eval₂ ι (b + δ 0) (P.G j) =
          (eval₂ ι (b + δ 0) (P.G j) - eval₂ ι b (P.G j)) + eval₂ ι b (P.G j) := by ring
      rw [e]; exact add_mem h1 h2)
    (by
      intro n w w' hw hw' hd j
      show eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
        (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) ∈ J ^ (n + 1)
      have hxd : ∀ l i, x w l i - x w' l i = w (P.arg l i) - w' (P.arg l i) := by
        intro l i; simp only [hxdef]; ring
      have hS : ∀ l, seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l) -
          ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) ∈ J ^ (n + 1) := fun l =>
        seriesEval_sub_sub_linear_mem_pow_succ J (seriesCoeff ι P l) (x w l) (x w' l) (hx w hw l) (hx w' hw' l) n
          (fun i => by rw [hxd]; exact hd _)
      have T1 := hasLinearTaylorEstimate (J := J) (f := ι) (b := b) (P.G j) n (δ w) (δ w') (hδ w hw) (hδ w' hw')
        (fun v => by
          cases v with
          | inl a => simpa [hδdef] using hd a
          | inr l =>
            simp only [hδdef, Sum.elim_inr]
            have e : seriesEval J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 - (seriesEval J (seriesCoeff ι P l) (x w' l) - seriesCoeff ι P l 0) =
                (seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l) -
                  ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) +
                ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) := by ring
            rw [e]
            exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (hS l))
              (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (by rw [hxd]; exact hd _)))
      have key1 : ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v) =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l)) := by
        rw [Fintype.sum_sum_type]
        simp only [hδdef, Sum.elim_inl, Sum.elim_inr]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      have hMa : ∀ a, ι (M0 j a) = eval₂ ι b (pderiv (Sum.inl a) (P.G j)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            ∑ i, if P.arg l i = a then seriesCoeff ι P l (Finsupp.single i 1) else 0 := by
        intro a
        have hev' : ∀ p, ι (eval bA p) = eval₂ ι b p := fun p => by
          rw [← coe_aeval_eq_eval]; exact hev p
        simp [hM0, map_add, map_sum, map_mul, hev, apply_ite, seriesCoeff]
        simp only [hev']
      have key2 : (ι.mapMatrix M0 *ᵥ w) j - (ι.mapMatrix M0 *ᵥ w') j =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        rw [← Pi.sub_apply (ι.mapMatrix M0 *ᵥ w), ← Matrix.mulVec_sub]
        have e0 : (ι.mapMatrix M0 *ᵥ (w - w')) j = ∑ a, ι (M0 j a) * (w a - w' a) := by
          simp [Matrix.mulVec, dotProduct]
        rw [e0, Finset.sum_congr rfl (fun a _ => by rw [hMa a])]
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_ite, ite_mul, Finset.sum_ite_eq, mul_assoc]
      have eS : ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) =
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l)) -
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        simp only [hxd, mul_sub, Finset.sum_sub_distrib]
      have e : eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
          (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) =
          (eval₂ ι (b + δ w) (P.G j) - eval₂ ι (b + δ w') (P.G j) -
            ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesEval J (seriesCoeff ι P l) (x w l) - seriesEval J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) := by
        linear_combination key1 - key2 - eS
      rw [e]
      exact add_mem T1 (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hS l)))
  refine ⟨fun a => ι (P.y₀ a) + w a, fun a => by simpa using hwJ a, fun j => ?_⟩
  rw [hvals]; exact congrFun hHw j

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem existsAdicCompletionRepresentative_of_complete {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {F : Type u}
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (I : Ideal A) : ExistsAdicCompletionRepresentative κ I (F := F) := by
  rintro hN f ⟨a₀, P, z, -, hf⟩
  have hfg : I.FG := IsNoetherian.noetherian I
  set ι := algebraMap A (AdicCompletion I A) with hι
  set J := I.map ι with hJ
  haveI : IsAdicComplete J (AdicCompletion I A) := AdicCompletion.isAdicComplete_self I hfg
  obtain ⟨y, hy, hsol⟩ := exists_solution_equations_of_isAdicComplete J ι (fun a ha => Ideal.mem_map_of_mem _ ha) P
  refine ⟨eval₂ ι (valuesWithPlaceholders J ι P y) z, fun π hπA π' hext => ?_⟩
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow J (hfg.map _) π' hext.2
  have hcomp : ∀ a, π a = π' (ι a) := fun a => (RingHom.congr_fun hext.1 a).symm
  have hyJ : ∀ l i, y (P.arg l i) ∈ J := fun l i => by
    have := add_mem (hy (P.arg l i)) (Ideal.mem_map_of_mem ι (P.harg l i))
    simpa using this
  have hphi : ∀ l, P.seriesValue π (fun a => π' (y a)) l = π' (valuesWithPlaceholders J ι P y (Sum.inr l)) := by
    intro l
    simp only [valuesWithPlaceholders, Sum.elim_inr]
    rw [map_seriesEval_eq_tsum J (seriesCoeff ι P l) _ (hyJ l) π' θ h0 h1 hb]
    simp only [ImplicitPresentation.seriesValue, seriesCoeff, hcomp]
  have hv : Sum.elim (fun a => π' (y a)) (P.seriesValue π fun a => π' (y a)) = π' ∘ valuesWithPlaceholders J ι P y := by
    funext v
    cases v with
    | inl a => simp [valuesWithPlaceholders]
    | inr l => exact hphi l
  have hπ : π = π'.comp ι := hext.1.symm
  have hsolπ : P.IsSolutionAt π (fun a => π' (y a)) := by
    refine ⟨fun j => ?_, fun a => ?_⟩
    · rw [hv, hπ, ← eval₂_comp_left, hsol j, map_zero]
    · rw [hcomp, ← map_sub]; exact hext.2.2 _ (hy a)
  rw [hf π hπA _ hsolπ, hv, hπ, ← eval₂_comp_left]

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution

theorem Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.forallCompleteAlgClosed_existsAdicCompletionRepresentative (κ : Type u) [Field κ] :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ (fun A _ _ F _ I => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ExistsAdicCompletionRepresentative κ I (F := F)) := by
  intro A _ _ F _ _ _ _ I
  exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.AdicCompleteSolution.existsAdicCompletionRepresentative_of_complete I

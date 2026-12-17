import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
open MvPolynomial Filter Topology Matrix

namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

section
variable {C : Type*} [CommRing C] (J : Ideal C)

theorem smodEq_pow_smul_top_iff (n : ℕ) (x y : C) :
    x ≡ y [SMOD (J ^ n • ⊤ : Submodule C C)] ↔ x - y ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem eq_of_forall_sub_mem_pow [IsHausdorff J C] (x y : C) (h : ∀ n : ℕ, x - y ∈ J ^ n) : x = y := by
  have : x - y = 0 := IsHausdorff.haus' (I := J) (x - y) (fun n => by
    rw [smodEq_pow_smul_top_iff, sub_zero]; exact h n)
  exact sub_eq_zero.mp this

theorem exists_limit_of_sub_mem_pow [IsPrecomplete J C] (s : ℕ → C) (hs : ∀ a b, a ≤ b → s b - s a ∈ J ^ a) :
    ∃ L, ∀ n, s n - L ∈ J ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) s (fun {a b} hab => by
      rw [smodEq_pow_smul_top_iff, ← neg_sub, neg_mem_iff]; exact hs a b hab)
  exact ⟨L, fun n => (smodEq_pow_smul_top_iff J n _ _).mp (hL n)⟩

theorem exists_eq_self_of_contracting [IsAdicComplete J C] {m : ℕ} (T : (Fin m → C) → (Fin m → C))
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
    exists_limit_of_sub_mem_pow J (fun k => f k i) (fun a b hab => hcauchy a b hab i)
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

theorem exists_eq_zero_of_isUnit_det_mod [IsAdicComplete J C] {m : ℕ} (H : (Fin m → C) → (Fin m → C))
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
  obtain ⟨w, hwJ, hTw⟩ := exists_eq_self_of_contracting J T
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

def monomialValue {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) : C := ∏ i, x i ^ d i

def totalDegree {k : ℕ} (d : Fin k →₀ ℕ) : ℕ := ∑ i, d i

omit [CommRing C] in
lemma totalDegree_add_single {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) :
    totalDegree (d + Finsupp.single i 1) = totalDegree d + 1 := by
  simp [totalDegree, Finset.sum_add_distrib, Finsupp.single_apply]

omit [CommRing C] in
lemma eq_zero_of_totalDegree_eq_zero {k : ℕ} {d : Fin k →₀ ℕ} (h : totalDegree d = 0) : d = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

omit [CommRing C] in
lemma apply_le_totalDegree {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) : d i ≤ totalDegree d :=
  Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit [CommRing C] in
lemma exists_eq_add_single_of_totalDegree_eq_succ {k : ℕ} (d : Fin k →₀ ℕ) (s : ℕ) (h : totalDegree d = s + 1) :
    ∃ i d', d = d' + Finsupp.single i 1 ∧ totalDegree d' = s := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra hc
    push_neg at hc
    have : totalDegree d = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hc i)
    omega
  have hd : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  refine ⟨i, d - Finsupp.single i 1, hd, ?_⟩
  have := totalDegree_add_single (d - Finsupp.single i 1) i
  rw [← hd] at this
  omega

lemma monomialValue_add_single {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) (i : Fin k) :
    monomialValue x (d + Finsupp.single i 1) = monomialValue x d * x i := by
  unfold monomialValue
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
  · simp

lemma monomialValue_zero {k : ℕ} (x : Fin k → C) : monomialValue x 0 = 1 := by simp [monomialValue]

lemma monomialValue_mem_pow_totalDegree {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) : monomialValue x d ∈ J ^ totalDegree d := by
  unfold monomialValue totalDegree
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

lemma monomialValue_sub_mem_pow {k : ℕ} (x x' : Fin k → C) (hx : ∀ i, x i ∈ J) (hx' : ∀ i, x' i ∈ J) (n : ℕ)
    (hd : ∀ i, x i - x' i ∈ J ^ n) :
    ∀ s (d : Fin k →₀ ℕ), totalDegree d = s + 1 → monomialValue x d - monomialValue x' d ∈ J ^ (n + s) := by
  intro s
  induction s with
  | zero =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d 0 hd1
    obtain rfl := eq_zero_of_totalDegree_eq_zero h0
    rw [monomialValue_add_single, monomialValue_add_single, monomialValue_zero, monomialValue_zero, one_mul, one_mul]
    simpa using hd i
  | succ s ih =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d _ hd1
    rw [monomialValue_add_single, monomialValue_add_single]
    have e : monomialValue x d' * x i - monomialValue x' d' * x' i = (monomialValue x d' - monomialValue x' d') * x i + monomialValue x' d' * (x i - x' i) := by
      ring
    rw [e]
    refine add_mem ?_ ?_
    · rw [show n + (s + 1) = (n + s) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (ih d' h0) (by simpa using hx i)
    · rw [show n + (s + 1) = (s + 1) + n by omega, pow_add]
      exact Ideal.mul_mem_mul (h0 ▸ monomialValue_mem_pow_totalDegree J x' hx' d') (hd i)

noncomputable def boxExponent {k : ℕ} (N : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

omit [CommRing C] in
lemma mem_Iic_boxExponent_iff {k : ℕ} (N : ℕ) (d : Fin k →₀ ℕ) : d ∈ Finset.Iic (boxExponent N) ↔ ∀ i, d i ≤ N := by
  rw [Finset.mem_Iic, Finsupp.le_def]; simp [boxExponent]

noncomputable def truncatedSum {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (N : ℕ) : C :=
  ∑ d ∈ Finset.Iic (boxExponent N), c d * monomialValue x d

lemma truncatedSum_sub_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    ∀ a b, a ≤ b → truncatedSum c x b - truncatedSum c x a ∈ J ^ a := by
  intro a b hab
  have hsub : Finset.Iic (boxExponent (k := k) a) ⊆ Finset.Iic (boxExponent b) := by
    intro d hd; rw [mem_Iic_boxExponent_iff] at hd ⊢; exact fun i => (hd i).trans hab
  unfold truncatedSum
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  simp only [Finset.mem_sdiff, mem_Iic_boxExponent_iff] at hd
  obtain ⟨i, hi⟩ : ∃ i, a < d i := by
    by_contra hc; push_neg at hc; exact hd.2 hc
  exact Ideal.pow_le_pow_right (by have := apply_le_totalDegree d i; omega) (monomialValue_mem_pow_totalDegree J x hx d)

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

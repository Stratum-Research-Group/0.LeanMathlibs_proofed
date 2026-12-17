import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds

structure IsUltrametricBoundFamily {R : Type*} [CommRing R] (N : ℝ≥0 → R → Prop) : Prop where
  zero : ∀ r, N r 0
  one : N 1 1
  add : ∀ {r x y}, N r x → N r y → N r (x + y)
  neg : ∀ {r x}, N r x → N r (-x)
  mul : ∀ {r s x y}, N r x → N s y → N (r * s) (x * y)
  mono : ∀ {r s x}, N r x → r ≤ s → N s x

variable {R : Type*} [CommRing R] {N : ℝ≥0 → R → Prop}

theorem IsUltrametricBoundFamily.sub (h : IsUltrametricBoundFamily N) {r x y} (hx : N r x) (hy : N r y) : N r (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

theorem IsUltrametricBoundFamily.sum (h : IsUltrametricBoundFamily N) {ι : Type*} (s : Finset ι) (f : ι → R) {r} (hf : ∀ i ∈ s, N r (f i)) : N r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem IsUltrametricBoundFamily.pow (h : IsUltrametricBoundFamily N) {r x} (hx : N r x) (n : ℕ) : N (r ^ n) (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact h.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact h.mul ih hx

def coeffBound (N : ℝ≥0 → R → Prop) (τ : Type*) : ℝ≥0 → MvPolynomial τ R → Prop := fun r P => ∀ d, N r (coeff d P)

theorem coeffBound_C (h : IsUltrametricBoundFamily N) {τ : Type*} {r x} (hx : N r x) : coeffBound N τ r (C x) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact h.zero r

theorem coeffBound_X (h : IsUltrametricBoundFamily N) {τ : Type*} (i : τ) : coeffBound N τ 1 (X i) := fun d => by
  classical
  rw [coeff_X']
  split_ifs
  · exact h.one
  · exact h.zero 1

theorem IsUltrametricBoundFamily.coeffBound (h : IsUltrametricBoundFamily N) (τ : Type*) : IsUltrametricBoundFamily (Desingularization.LogResolution.ThickLocalUniformization.GaussBounds.coeffBound N τ) where
  zero r d := by simpa using h.zero r
  one := by simpa using coeffBound_C (τ := τ) h h.one
  add hx hy d := by
    rw [MvPolynomial.coeff_add_apply]
    exact h.add (hx d) (hy d)
  neg hx d := by
    rw [MvPolynomial.coeff_neg]
    exact h.neg (hx d)
  mul hx hy d := by
    classical
    rw [coeff_mul]
    exact h.sum _ _ fun x _ => h.mul (hx _) (hy _)
  mono hx hr d := h.mono (hx d) hr

theorem isUltrametricBoundFamily_valuation_le {K : Type*} [Field K] (v : Valuation K ℝ≥0) : IsUltrametricBoundFamily fun r x => v x ≤ r where
  zero r := by simp
  one := by simp
  add hx hy := v.map_add_le hx hy
  neg hx := by simpa using hx
  mul hx hy := by
    rw [map_mul]
    exact mul_le_mul' hx hy
  mono hx hr := hx.trans hr

def BoundedWithCloseDifference (N : ℝ≥0 → R → Prop) (c η : ℝ≥0) (x y : R) : Prop := N c x ∧ N c y ∧ N (c * η) (x - y)

theorem BoundedWithCloseDifference.mono (h : IsUltrametricBoundFamily N) {c c' η x y} (a : BoundedWithCloseDifference N c η x y) (hc : c ≤ c') : BoundedWithCloseDifference N c' η x y :=
  ⟨h.mono a.1 hc, h.mono a.2.1 hc, h.mono a.2.2 (mul_le_mul_of_nonneg_right hc (by simp))⟩

theorem BoundedWithCloseDifference.mul (h : IsUltrametricBoundFamily N) {c c' η x y x' y'} (a : BoundedWithCloseDifference N c η x y) (b : BoundedWithCloseDifference N c' η x' y') :
    BoundedWithCloseDifference N (c * c') η (x * x') (y * y') := by
  refine ⟨h.mul a.1 b.1, h.mul a.2.1 b.2.1, ?_⟩
  have e : x * x' - y * y' = (x - y) * x' + y * (x' - y') := by ring
  rw [e]
  refine h.add (h.mono (h.mul a.2.2 b.1) (le_of_eq (by ring))) (h.mono (h.mul a.2.1 b.2.2) (le_of_eq (by ring)))

theorem BoundedWithCloseDifference.refl (h : IsUltrametricBoundFamily N) {c η x} (a : N c x) : BoundedWithCloseDifference N c η x x := ⟨a, a, by simpa using h.zero _⟩

theorem BoundedWithCloseDifference.sum (h : IsUltrametricBoundFamily N) {ι : Type*} (s : Finset ι) (f g : ι → R) {c η} (a : ∀ i ∈ s, BoundedWithCloseDifference N c η (f i) (g i)) :
    BoundedWithCloseDifference N c η (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨h.sum _ _ fun i hi => (a i hi).1, h.sum _ _ fun i hi => (a i hi).2.1, by
    rw [← Finset.sum_sub_distrib]
    exact h.sum _ _ fun i hi => (a i hi).2.2⟩

theorem BoundedWithCloseDifference.pow (h : IsUltrametricBoundFamily N) {c η x y} (a : BoundedWithCloseDifference N c η x y) (n : ℕ) : BoundedWithCloseDifference N (c ^ n) η (x ^ n) (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact BoundedWithCloseDifference.refl h h.one
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact ih.mul h a

theorem BoundedWithCloseDifference.prod_pow (h : IsUltrametricBoundFamily N) {ι : Type*} (s : Finset ι) (x y : ι → R) (d : ι → ℕ) {c η} (a : ∀ i, BoundedWithCloseDifference N c η (x i) (y i)) :
    BoundedWithCloseDifference N (c ^ ∑ i ∈ s, d i) η (∏ i ∈ s, x i ^ d i) (∏ i ∈ s, y i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, pow_zero]
    exact BoundedWithCloseDifference.refl h h.one
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, pow_add]
    exact ((a j).pow h _).mul h ih

variable {κ : Type*} [CommRing κ] {M : ℕ}

noncomputable def evalWithConstants (cst : κ → R) (x : Fin M → R) (G : MvPolynomial (Fin M) κ) : R :=
  ∑ d ∈ G.support, cst (coeff d G) * ∏ i, x i ^ d i

theorem map_evalWithConstants {S : Type*} [CommRing S] (φ : R →+* S) (cst : κ → R) (x : Fin M → R) (G : MvPolynomial (Fin M) κ) :
    φ (evalWithConstants cst x G) = evalWithConstants (φ ∘ cst) (φ ∘ x) G := by
  simp [evalWithConstants, map_sum, map_mul, map_prod, map_pow]

theorem evalWithConstants_congr {cst cst' : κ → R} (x : Fin M → R) (G : MvPolynomial (Fin M) κ)
    (h : ∀ d ∈ G.support, cst (coeff d G) = cst' (coeff d G)) : evalWithConstants cst x G = evalWithConstants cst' x G :=
  Finset.sum_congr rfl fun d hd => by rw [h d hd]

theorem aeval_eq_evalWithConstants [Algebra κ R] (x : Fin M → R) (G : MvPolynomial (Fin M) κ) : aeval x G = evalWithConstants (algebraMap κ R) x G := by
  rw [aeval_def, eval₂_eq']
  rfl

theorem BoundedWithCloseDifference.evalWithConstants (h : IsUltrametricBoundFamily N) {c η : ℝ≥0} (hc : 1 ≤ c) (cst cst' : κ → R) (x y : Fin M → R) (G : MvPolynomial (Fin M) κ)
    (a : ∀ i, BoundedWithCloseDifference N c η (x i) (y i)) (b : ∀ d ∈ G.support, BoundedWithCloseDifference N 1 η (cst (coeff d G)) (cst' (coeff d G))) {n : ℕ}
    (hn : G.totalDegree ≤ n) : BoundedWithCloseDifference N (c ^ n) η (Desingularization.LogResolution.ThickLocalUniformization.GaussBounds.evalWithConstants cst x G) (Desingularization.LogResolution.ThickLocalUniformization.GaussBounds.evalWithConstants cst' y G) :=
  BoundedWithCloseDifference.sum h _ _ _ fun d hd => ((b d hd).mul h (BoundedWithCloseDifference.prod_pow h _ x y d a)).mono h (by
    rw [one_mul]
    refine pow_le_pow_right₀ hc (le_trans ?_ ((le_totalDegree hd).trans hn))
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)])

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds

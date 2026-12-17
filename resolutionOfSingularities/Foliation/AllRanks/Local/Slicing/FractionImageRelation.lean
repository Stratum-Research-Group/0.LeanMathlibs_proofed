import Foliation.AllRanks.Local.Slicing.PowerSeriesNewton

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace Foliation.AllRanks.Local.Slicing

section

open Polynomial

section Img

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) {T : Type*} [CommRing T] [IsDomain T]
  (im : S →+* T)

def FractionImage (z : K) (x : FractionRing T) : Prop :=
  ∃ a b : S, (b : K) ≠ 0 ∧ z = a / b ∧ algebraMap T (FractionRing T) (im a) = algebraMap T (FractionRing T) (im b) * x

variable {S im}

theorem algebraMap_subalgebraHom_ne_zero (him : Function.Injective im) {b : S} (hb : (b : K) ≠ 0) :
    algebraMap T (FractionRing T) (im b) ≠ 0 := by
  rw [_root_.map_ne_zero_iff _ (IsFractionRing.injective T (FractionRing T))]
  intro h
  apply hb
  have : b = 0 := him (h.trans (_root_.map_zero im).symm)
  rw [this]; rfl

theorem fractionImage_unique (him : Function.Injective im) {z : K} {x x' : FractionRing T} (h1 : FractionImage S im z x)
    (h2 : FractionImage S im z x') : x = x' := by
  obtain ⟨a, b, hb, rfl, hab⟩ := h1
  obtain ⟨a', b', hb', he, hab'⟩ := h2
  have hcross : a * b' = a' * b := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    field_simp at he
    linear_combination he
  have h3 := congrArg (fun t => algebraMap T (FractionRing T) (im t)) hcross
  simp only [_root_.map_mul] at h3
  rw [hab, hab'] at h3
  have hb0 := algebraMap_subalgebraHom_ne_zero him hb
  have hb0' := algebraMap_subalgebraHom_ne_zero him hb'
  have : algebraMap T (FractionRing T) (im b) * algebraMap T (FractionRing T) (im b') * (x - x') = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero hb0 hb0')
  · exact sub_eq_zero.mp h

theorem fractionImage_of_mem (c : S) : FractionImage S im (c : K) (algebraMap T (FractionRing T) (im c)) :=
  ⟨c, 1, by simp, by simp, by simp⟩

theorem fractionImage_sub (him : Function.Injective im) {z z' : K} {x x' : FractionRing T} (h1 : FractionImage S im z x)
    (h2 : FractionImage S im z' x') : FractionImage S im (z - z') (x - x') := by
  obtain ⟨a, b, hb, rfl, hab⟩ := h1
  obtain ⟨a', b', hb', rfl, hab'⟩ := h2
  refine ⟨a * b' - a' * b, b * b', by simp [hb, hb'], by simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]; field_simp, ?_⟩
  simp only [_root_.map_sub, _root_.map_mul]
  rw [hab, hab']; ring

theorem fractionImage_mul (him : Function.Injective im) {z z' : K} {x x' : FractionRing T} (h1 : FractionImage S im z x)
    (h2 : FractionImage S im z' x') : FractionImage S im (z * z') (x * x') := by
  obtain ⟨a, b, hb, rfl, hab⟩ := h1
  obtain ⟨a', b', hb', rfl, hab'⟩ := h2
  refine ⟨a * a', b * b', by simp [hb, hb'], by simp only [Subalgebra.coe_mul]; field_simp, ?_⟩
  simp only [_root_.map_mul]
  rw [hab, hab']; ring

theorem prod_pow_toNat_add_eq_prod_zpow_mul {F : Type*} [Field F] {r : ℕ} (y : Fin r → F) (hy : ∀ j, y j ≠ 0) (μ : Fin r → ℤ) (M : ℕ)
    (hM : ∀ j, 0 ≤ μ j + M) :
    (∏ j, y j ^ (μ j + M).toNat) = (∏ j, y j ^ μ j) * ∏ j, y j ^ M := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hy j), Int.toNat_of_nonneg (hM j)]

theorem fractionImage_unit_mul_laurentMonomial (him : Function.Injective im) {r : ℕ} (xp : Fin r → S) (hxp : ∀ j, (xp j : K) ≠ 0)
    {z : K} {x : FractionRing T} (hz : FractionImage S im z x) (w : S) (μ : Fin r → ℤ)
    (he : z = (w : K) * ∏ j, (xp j : K) ^ μ j) :
    x = algebraMap T (FractionRing T) (im w) * ∏ j, algebraMap T (FractionRing T) (im (xp j)) ^ μ j := by
  obtain ⟨a, b, hb, rfl, hab⟩ := hz
  set M : ℕ := ∑ j, (μ j).natAbs
  have hM : ∀ j, 0 ≤ μ j + M := fun j => by
    have h1 : (μ j).natAbs ≤ M := Finset.single_le_sum (f := fun j => (μ j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 : -(μ j) ≤ (μ j).natAbs := by omega
    omega
  have hxF : ∀ j, algebraMap T (FractionRing T) (im (xp j)) ≠ 0 := fun j => algebraMap_subalgebraHom_ne_zero him (hxp j)

  have hS : a * ∏ j, xp j ^ M = b * w * ∏ j, xp j ^ (μ j + M).toNat := by
    apply Subtype.ext
    push_cast
    rw [prod_pow_toNat_add_eq_prod_zpow_mul (fun j => (xp j : K)) hxp μ M hM]
    field_simp at he
    rw [he]; ring
  have h3 := congrArg (fun t => algebraMap T (FractionRing T) (im t)) hS
  simp only [_root_.map_mul, _root_.map_prod, _root_.map_pow] at h3
  rw [prod_pow_toNat_add_eq_prod_zpow_mul _ hxF μ M hM, hab] at h3
  have hb0 := algebraMap_subalgebraHom_ne_zero him hb
  have hP : (∏ j, algebraMap T (FractionRing T) (im (xp j)) ^ M) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hxF j)
  have : algebraMap T (FractionRing T) (im b) * (∏ j, algebraMap T (FractionRing T) (im (xp j)) ^ M) *
      (x - algebraMap T (FractionRing T) (im w) * ∏ j, algebraMap T (FractionRing T) (im (xp j)) ^ μ j) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero hb0 hP)
  · exact sub_eq_zero.mp h

end Img

section Spol

variable {A : Type*} [CommRing A]

noncomputable def scaledPolynomial (c : ℕ → A) (D : ℕ) (π : A) : A[X] :=
  ∑ i ∈ Finset.range (D + 1), C (c i * π ^ (D - i)) * X ^ i

theorem scaledPolynomial_coeff (c : ℕ → A) (D : ℕ) (π : A) (i : ℕ) :
    (scaledPolynomial c D π).coeff i = if i ≤ D then c i * π ^ (D - i) else 0 := by
  classical
  simp only [scaledPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem scaledPolynomial_eval_mul (c : ℕ → A) (D : ℕ) (π a : A) :
    (scaledPolynomial c D π).eval (π * a) = π ^ D * ∑ i ∈ Finset.range (D + 1), c i * a ^ i := by
  simp only [scaledPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_sub_mul_pow π hiD]; ring

theorem scaledPolynomial_derivative_eval_mul (c : ℕ → A) (D : ℕ) (π a : A) :
    (derivative (scaledPolynomial c D π)).eval (π * a) = π ^ (D - 1) * ∑ i ∈ Finset.range (D + 1), c i * i * a ^ (i - 1) := by
  simp only [scaledPolynomial, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have e : π ^ (D - i) * π ^ (i - 1) = π ^ (D - 1) := by rw [← pow_add]; congr 1; omega
    rw [mul_pow]
    linear_combination (c i * (i : A) * a ^ (i - 1)) * e

theorem scaledPolynomial_map {B : Type*} [CommRing B] (g : A →+* B) (c : ℕ → A) (D : ℕ) (π : A) :
    (scaledPolynomial c D π).map g = scaledPolynomial (fun i => g (c i)) D (g π) := by
  simp [scaledPolynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

theorem eval_eq_sum_range_of_natDegree_le {p : A[X]} {D : ℕ} (hp : p.natDegree ≤ D) (a : A) :
    p.eval a = ∑ i ∈ Finset.range (D + 1), p.coeff i * a ^ i :=
  eval_eq_sum_range' (Nat.lt_succ_of_le hp) a

theorem derivative_eval_eq_sum_range_of_natDegree_le {p : A[X]} {D : ℕ} (hp : p.natDegree ≤ D) (a : A) :
    p.derivative.eval a = ∑ i ∈ Finset.range (D + 1), p.coeff i * i * a ^ (i - 1) := by
  rw [derivative_eval]
  exact sum_over_range' p (fun n => by simp) (D + 1) (Nat.lt_succ_of_le hp)

end Spol

section OneAdd

variable {T : Type*} [CommRing T] [IsDomain T]

def IsOneAddMem (J : Ideal T) (x : FractionRing T) : Prop := ∃ s ∈ J, x = algebraMap T (FractionRing T) (1 + s)

theorem isOneAddMem_one (J : Ideal T) : IsOneAddMem J 1 := ⟨0, J.zero_mem, by simp⟩

theorem isOneAddMem_mul {J : Ideal T} {x y : FractionRing T} (hx : IsOneAddMem J x) (hy : IsOneAddMem J y) : IsOneAddMem J (x * y) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨s + t + s * t, J.add_mem (J.add_mem hs ht) (J.mul_mem_right _ hs), by rw [← _root_.map_mul]; congr 1; ring⟩

theorem isOneAddMem_mono {J J' : Ideal T} (h : J ≤ J') {x : FractionRing T} (hx : IsOneAddMem J x) : IsOneAddMem J' x := by
  obtain ⟨s, hs, rfl⟩ := hx; exact ⟨s, h hs, rfl⟩

theorem isUnit_one_add_of_mem_maximalIdeal [IsLocalRing T] {s : T} (hs : s ∈ IsLocalRing.maximalIdeal T) : IsUnit (1 + s) := by
  by_contra hn
  have h1 : 1 + s ∈ IsLocalRing.maximalIdeal T := hn
  have : (1 : T) ∈ IsLocalRing.maximalIdeal T := by
    have := Ideal.sub_mem _ h1 hs
    rwa [add_sub_cancel_right] at this
  exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr this)

theorem isOneAddMem_inv [IsLocalRing T] {J : Ideal T} (hJ : J ≤ IsLocalRing.maximalIdeal T) {x : FractionRing T}
    (hx : IsOneAddMem J x) : IsOneAddMem J x⁻¹ := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨u, hu⟩ := isUnit_one_add_of_mem_maximalIdeal (hJ hs)
  refine ⟨-(s * ↑u⁻¹), J.neg_mem (J.mul_mem_right _ hs), ?_⟩
  have e : (1 : T) + -(s * ↑u⁻¹) = ↑u⁻¹ := by
    have : (1 + s) * ↑u⁻¹ = (1 : T) := by rw [← hu, Units.mul_inv]
    linear_combination (-1 : T) * this
  rw [e, ← hu]
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀]
  · rw [← _root_.map_mul, Units.inv_mul, _root_.map_one]
  · rw [_root_.map_ne_zero_iff _ (IsFractionRing.injective T _)]; exact u.ne_zero

theorem isOneAddMem_zpow [IsLocalRing T] {J : Ideal T} (hJ : J ≤ IsLocalRing.maximalIdeal T) {x : FractionRing T}
    (hx : IsOneAddMem J x) (n : ℤ) : IsOneAddMem J (x ^ n) := by
  have hpow : ∀ m : ℕ, IsOneAddMem J (x ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact isOneAddMem_one J
    | succ m ih => rw [pow_succ]; exact isOneAddMem_mul ih hx
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  · rw [zpow_negSucc]; exact isOneAddMem_inv hJ (hpow (m + 1))

theorem isOneAddMem_prod [IsLocalRing T] {J : Ideal T} {ι : Type*} (s : Finset ι) (f : ι → FractionRing T)
    (hf : ∀ i ∈ s, IsOneAddMem J (f i)) : IsOneAddMem J (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isOneAddMem_one J
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isOneAddMem_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OneAdd

end

end Foliation.AllRanks.Local.Slicing

import Desingularization.LogResolution.UniformizationStates.TaylorStarData
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {A : Type*} [CommRing A]

structure IsUltrametricSubmultiplicative (ν : A → ℝ≥0) : Prop where
  zero : ν 0 = 0
  add : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)
  neg : ∀ a, ν (-a) = ν a
  mul : ∀ a b, ν (a * b) ≤ ν a * ν b
  one : ν 1 ≤ 1

variable {ν : A → ℝ≥0}

theorem IsUltrametricSubmultiplicative.apply_sub_le (h : IsUltrametricSubmultiplicative ν) (a b : A) : ν (a - b) ≤ max (ν a) (ν b) := by
  rw [sub_eq_add_neg, ← h.neg b]; exact h.add _ _

theorem IsUltrametricSubmultiplicative.apply_sum_le (h : IsUltrametricSubmultiplicative ν) {ι : Type*} (s : Finset ι) (f : ι → A) {B : ℝ≥0}
    (hf : ∀ i ∈ s, ν (f i) ≤ B) : ν (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem IsUltrametricSubmultiplicative.apply_pow_le (h : IsUltrametricSubmultiplicative ν) (a : A) (m : ℕ) : ν (a ^ m) ≤ ν a ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact h.one
  | succ m ih => rw [pow_succ, pow_succ]; exact (h.mul _ _).trans (mul_le_mul' ih le_rfl)

theorem IsUltrametricSubmultiplicative.apply_prod_le (h : IsUltrametricSubmultiplicative ν) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h.mul _ _).trans (mul_le_mul' le_rfl ih)

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] (ℓ : H → A) (p : ℕ) {n : ℕ} (u : Fin n → H)
  (e : H → (Fin n → Fin p) → H)

def ringMonomial (ut : Fin n → A) (I : Fin n → Fin p) : A := ∏ i, ut i ^ (I i : ℕ)

noncomputable def teichmullerApprox : ℕ → H → A
  | 0, y => ℓ y
  | N + 1, y => ∑ I, ringMonomial p (ℓ ∘ u) I * teichmullerApprox N (e y I) ^ p

variable {ℓ p u e}

theorem teichmullerApprox_succ (N : ℕ) (y : H) :
    teichmullerApprox ℓ p u e (N + 1) y = ∑ I, ringMonomial p (ℓ ∘ u) I * teichmullerApprox ℓ p u e N (e y I) ^ p :=
  rfl

variable (π : A →+* H) (hπ : ∀ y, π (ℓ y) = y) (he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p)
include hπ he in
theorem map_teichmullerApprox (N : ℕ) (y : H) : π (teichmullerApprox ℓ p u e N y) = y := by
  induction N generalizing y with
  | zero => exact hπ y
  | succ N ih =>
    rw [teichmullerApprox_succ, map_sum, he y]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, ih, ringMonomial, evalMonomial, map_prod]
    simp only [map_pow, Function.comp_apply, hπ]
    rw [← he y]

theorem apply_ringMonomial_le_evalMonomial {ν : A → ℝ≥0} (hν : IsUltrametricSubmultiplicative ν) (vH : Valuation H ℝ≥0) (hνℓ : ∀ y, ν (ℓ y) ≤ vH y)
    (I : Fin n → Fin p) : ν (ringMonomial p (ℓ ∘ u) I) ≤ vH (evalMonomial u I) := by
  refine (hν.apply_prod_le _ _).trans ?_
  rw [evalMonomial, map_prod]
  exact Finset.prod_le_prod' fun i _ => (hν.apply_pow_le _ _).trans
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hνℓ _) _)

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}

structure TeichmullerData (ℓ : H → A) (p : ℕ) (u : Fin n → H) (e : H → (Fin n → Fin p) → H) (π : A →+* H)
    (ν Nn : A → ℝ≥0) (vH : Valuation H ℝ≥0) (ϑ c : ℝ≥0) : Prop where
  hπ : ∀ y, π (ℓ y) = y
  he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p
  hbd : ∀ y I, vH (evalMonomial u I * e y I ^ p) ≤ c * vH y
  hν : IsUltrametricSubmultiplicative ν
  hN : IsUltrametricSubmultiplicative Nn
  hνℓ : ∀ y, ν (ℓ y) ≤ vH y
  hNℓ : ∀ y, Nn (ℓ y) ≤ vH y
  hker : ∀ g, π g = 0 → ν g ≤ ϑ * Nn g
  hc : 1 ≤ c
  hr : c * (ϑ * c) ^ (p - 1) ≤ 1

variable [CharP A p] [Fact p.Prime]

theorem TeichmullerData.teichmullerApprox_one_sub_zero_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (y : H) :
    ν (teichmullerApprox ℓ p u e 1 y - teichmullerApprox ℓ p u e 0 y) ≤ ϑ * c * vH y := by
  have h0 : π (teichmullerApprox ℓ p u e 1 y - teichmullerApprox ℓ p u e 0 y) = 0 := by
    rw [map_sub, map_teichmullerApprox π T.hπ T.he, map_teichmullerApprox π T.hπ T.he, sub_self]
  refine (T.hker _ h0).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((T.hN.apply_sub_le _ _).trans (max_le ?_ ?_))
  · rw [teichmullerApprox_succ]
    refine T.hN.apply_sum_le _ _ fun I _ => ?_
    refine (T.hN.mul _ _).trans ?_
    refine le_trans ?_ (T.hbd y I)
    rw [map_mul, map_pow]
    exact mul_le_mul' (apply_ringMonomial_le_evalMonomial T.hN vH T.hNℓ I)
      ((T.hN.apply_pow_le _ _).trans (pow_le_pow_left₀ zero_le (T.hNℓ _) _))
  · exact (T.hNℓ y).trans (le_mul_of_one_le_left zero_le T.hc)

theorem TeichmullerData.teichmullerApprox_succ_succ_sub_le_of_succ_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (B : ℝ≥0)
    (ih : ∀ z, ν (teichmullerApprox ℓ p u e (N + 1) z - teichmullerApprox ℓ p u e N z) ≤ B * vH z) (y : H) :
    ν (teichmullerApprox ℓ p u e (N + 2) y - teichmullerApprox ℓ p u e (N + 1) y) ≤ B ^ p * (c * vH y) := by
  rw [teichmullerApprox_succ (N + 1), teichmullerApprox_succ N, ← Finset.sum_sub_distrib]
  refine T.hν.apply_sum_le _ _ fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char]
  refine (T.hν.mul _ _).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (T.hbd y I))
  rw [map_mul, map_pow, mul_left_comm, ← mul_pow]
  exact mul_le_mul' (apply_ringMonomial_le_evalMonomial T.hν vH T.hνℓ I) ((T.hν.apply_pow_le _ _).trans
    (pow_le_pow_left₀ zero_le (ih _) _))

theorem TeichmullerData.teichmullerApprox_succ_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (y : H) :
    ν (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y) ≤
      ϑ * c * (c * (ϑ * c) ^ (p - 1)) ^ N * vH y := by
  induction N generalizing y with
  | zero => simpa using T.teichmullerApprox_one_sub_zero_le y
  | succ N ih =>
    refine (T.teichmullerApprox_succ_succ_sub_le_of_succ_sub_le N _ ih y).trans ?_
    have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
    set r := c * (ϑ * c) ^ (p - 1) with hr
    have hrN : r ^ (N * p) ≤ r ^ N :=
      pow_le_pow_of_le_one zero_le T.hr (Nat.le_mul_of_pos_right N (Fact.out : p.Prime).pos)
    have hrc : c * (ϑ * c) ^ p = r * (ϑ * c) := by
      rw [hr]; conv_lhs => rw [hp, pow_succ]
      ring
    calc (ϑ * c * r ^ N) ^ p * (c * vH y) = c * (ϑ * c) ^ p * r ^ (N * p) * vH y := by
          rw [mul_pow (ϑ * c) (r ^ N) p, ← pow_mul]; ring
      _ = r * (ϑ * c) * r ^ (N * p) * vH y := by rw [hrc]
      _ ≤ r * (ϑ * c) * r ^ N * vH y := mul_le_mul' (mul_le_mul' le_rfl hrN) le_rfl
      _ = ϑ * c * r ^ (N + 1) * vH y := by ring

theorem TeichmullerData.teichmullerApprox_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (y : H) :
    ν (teichmullerApprox ℓ p u e N y - ℓ y) ≤ ϑ * c * vH y := by
  induction N with
  | zero => rw [show teichmullerApprox ℓ p u e 0 y = ℓ y from rfl, sub_self, T.hν.zero]; exact zero_le
  | succ N ih =>
    have e1 : teichmullerApprox ℓ p u e (N + 1) y - ℓ y =
        (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y) + (teichmullerApprox ℓ p u e N y - ℓ y) := by ring
    rw [e1]
    refine (T.hν.add _ _).trans (max_le ((T.teichmullerApprox_succ_sub_le N y).trans ?_) ih)
    exact mul_le_mul' (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le T.hr)) le_rfl

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

import Mathlib

namespace Foliation.Curves.LocalToGlobal

open Finset

section principal

variable {K L' : Type*} [Field K] [Field L'] [Algebra K L']

theorem isPrincipal_of_span_map_eq_singleton (O : Subring K) (O' : Subring L') [IsLocalRing O']
    (hK : ∀ x : K, algebraMap K L' x ∈ O' → x ∈ O)
    (D : Submodule O K) (ν : L')
    (hD : Submodule.span O' (algebraMap K L' '' (D : Set K)) = Submodule.span O' {ν}) :
    ∃ f ∈ D, D = Submodule.span O {f} ∧ ∃ u : O'ˣ, algebraMap K L' f = (u : L') * ν := by

  have hmul : ∀ x ∈ D, ∃ w : O', algebraMap K L' x = (w : L') * ν := by
    intro x hx
    have : algebraMap K L' x ∈ Submodule.span O' {ν} := by
      rw [← hD]; exact Submodule.subset_span ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨w, by rw [← hw]; rfl⟩
  by_cases hν : ν = 0
  · refine ⟨0, D.zero_mem, ?_, 1, by simp [hν]⟩
    rw [Submodule.span_singleton_eq_bot.mpr rfl, eq_bot_iff]
    intro x hx
    obtain ⟨w, hw⟩ := hmul x hx
    rw [hν, mul_zero, map_eq_zero_iff _ (algebraMap K L').injective] at hw
    rw [hw]; exact Submodule.zero_mem _
  ·
    have hνmem : ν ∈ Submodule.span O' (algebraMap K L' '' (D : Set K)) := by
      rw [hD]; exact Submodule.mem_span_singleton_self ν
    obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hνmem
    choose d hdD hdg using fun k => (g k).2
    choose w hw using fun k => hmul (d k) (hdD k)
    have h1 : ∑ k, c k * w k = 1 := by
      apply Subtype.ext
      have e : (∑ k, ((c k : L') * (w k : L'))) * ν = 1 * ν := by
        rw [one_mul, Finset.sum_mul]
        conv_rhs => rw [← hsum]
        refine Finset.sum_congr rfl fun k _ => ?_
        show _ = (c k : L') * (g k : L')
        rw [← hdg k, hw k, mul_assoc]
      have e2 := mul_right_cancel₀ hν e
      simpa using e2

    have hex : ∃ k, IsUnit (c k * w k) := by
      by_contra hno
      push Not at hno
      have : ∑ k, c k * w k ∈ IsLocalRing.maximalIdeal O' :=
        Ideal.sum_mem _ fun k _ => (IsLocalRing.mem_maximalIdeal _).mpr (hno k)
      rw [h1] at this
      exact (IsLocalRing.maximalIdeal.isMaximal O').ne_top ((Ideal.eq_top_iff_one _).mpr this)
    obtain ⟨k0, hk0⟩ := hex
    have hwu : IsUnit (w k0) := isUnit_of_mul_isUnit_right hk0
    obtain ⟨u, hu⟩ := hwu
    set f := d k0
    have hf : algebraMap K L' f = (u : L') * ν := by rw [hw k0, ← hu]
    have hf0 : algebraMap K L' f ≠ 0 := by
      rw [hf]; exact mul_ne_zero (fun h => u.ne_zero (Subtype.ext h)) hν
    refine ⟨f, hdD k0, le_antisymm (fun x hx => ?_) ?_, u, hf⟩
    · obtain ⟨wx, hwx⟩ := hmul x hx
      have hq : algebraMap K L' (x / f) ∈ O' := by
        rw [map_div₀, hwx, hf]
        have : (wx : L') * ν / ((u : L') * ν) = ((wx * (u⁻¹ : O'ˣ) : O') : L') := by
          have hu1 : ((u : O') : L') * ((u⁻¹ : O'ˣ) : O') = 1 := by
            rw [← Subring.coe_mul, Units.mul_inv]; rfl
          field_simp [hν]
          rw [Subring.coe_mul, mul_left_comm, hu1, mul_one]
        rw [this]; exact (wx * (u⁻¹ : O'ˣ)).2
      have hxf : x = (⟨x / f, hK _ hq⟩ : O) • f := by
        have : f ≠ 0 := fun h => hf0 (by rw [h, _root_.map_zero])
        show x = x / f * f
        rw [div_mul_cancel₀ x this]
      rw [hxf]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hdD k0

end principal

section kummer

variable {L : Type*} [Field L]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (y : L) (hy : y ≠ 0) (e : ι → ℤ) :
    ∏ x ∈ s, y ^ e x = y ^ ∑ x ∈ s, e x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hy]

theorem prod_kummerRoot_zpow_eq_prod_zpow {r : ℕ} (m : ℕ) (hm : m ≠ 0) (A Q : Fin r → Fin r → ℤ)
    (hQA : ∀ i k, ∑ j, Q i j * A k j = if i = k then (m : ℤ) else 0)
    (ρ f : Fin r → L) (hρ0 : ∀ j, ρ j ≠ 0) (hρ : ∀ j, ρ j ^ m = f j)
    (b a : Fin r → ℤ) (hab : ∀ k, a k = ∑ j, b j * A k j) :
    ∏ i, (∏ j, ρ j ^ Q i j) ^ a i = ∏ j, f j ^ b j := by

  have hAQ : ∀ l j, ∑ i, A i l * Q i j = if l = j then (m : ℤ) else 0 := by
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    let Qq : Matrix (Fin r) (Fin r) ℚ := (m : ℚ)⁻¹ • Matrix.of (fun i j => (Q i j : ℚ))
    let At : Matrix (Fin r) (Fin r) ℚ := Matrix.of (fun i j => (A j i : ℚ))
    have h1 : Qq * At = 1 := by
      ext i k
      simp only [Qq, At, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Matrix.one_apply]
      have h := congrArg (fun z : ℤ => (z : ℚ)) (hQA i k)
      simp only [Int.cast_sum, Int.cast_mul] at h
      have e : ∑ j, (m : ℚ)⁻¹ * (Q i j : ℚ) * (A k j : ℚ) = (m : ℚ)⁻¹ * ∑ j, (Q i j : ℚ) * (A k j : ℚ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, h]
      split_ifs <;> simp [hmq]
    have h2 : At * Qq = 1 := mul_eq_one_comm.mp h1
    intro l j
    have h := congrFun (congrFun h2 l) j
    simp only [Qq, At, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.one_apply] at h
    have h' : (∑ x, (A x l : ℚ) * (Q x j : ℚ)) = (m : ℚ) * (if l = j then 1 else 0) := by
      rw [← h, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; field_simp
    have e : ((∑ i, A i l * Q i j : ℤ) : ℚ) = ((if l = j then (m : ℤ) else 0 : ℤ) : ℚ) := by
      push_cast; rw [h']; split_ifs <;> simp
    exact_mod_cast e
  have hexp : ∀ j, ∑ i, a i * Q i j = (m : ℤ) * b j := by
    intro j
    simp_rw [hab, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hAQ]
    simp [mul_comm]
  calc ∏ i, (∏ j, ρ j ^ Q i j) ^ a i = ∏ i, ∏ j, ρ j ^ (a i * Q i j) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ j, ρ j ^ (∑ i, a i * Q i j) := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact prod_zpow_eq_zpow_sum _ _ (hρ0 j) _
    _ = ∏ j, f j ^ b j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hexp j, zpow_mul, zpow_natCast, hρ j]

theorem prod_zpow_unit_mul_monomial_eq {r : ℕ} (m : ℕ) (A Q : Fin r → Fin r → ℤ)
    (hQA : ∀ i k, ∑ j, Q i j * A k j = if i = k then (m : ℤ) else 0)
    (n u f : Fin r → L) (hn0 : ∀ k, n k ≠ 0)
    (hf : ∀ j, f j = u j * ∏ k, n k ^ A k j) (i : Fin r) :
    ∏ j, f j ^ Q i j = (∏ j, u j ^ Q i j) * n i ^ m := by
  have hexp : ∀ k, ∑ j, A k j * Q i j = if i = k then (m : ℤ) else 0 := by
    intro k; rw [← hQA i k]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hf, mul_zpow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  have : ∀ k, ∏ j, n k ^ (A k j * Q i j) = n k ^ (if i = k then (m : ℤ) else 0) := by
    intro k; rw [prod_zpow_eq_zpow_sum _ _ (hn0 k), hexp k]
  rw [Finset.prod_congr rfl fun k _ => this k]
  rw [Finset.prod_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk), zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [if_pos rfl, zpow_natCast]

end kummer

section shift

variable {K : Type*} [Field K]

def divisorialModule {r : ℕ} (ord : Fin r → AddValuation K (WithTop ℤ)) (V : Set (AddValuation K (WithTop ℤ)))
    (a : Fin r → ℤ) : Set K :=
  {f | (∀ i, ((a i : ℤ) : WithTop ℤ) ≤ ord i f) ∧ ∀ v ∈ V, (0 : WithTop ℤ) ≤ v f}

theorem addValuation_prod_pow {r : ℕ} (v : AddValuation K (WithTop ℤ)) (G : Fin r → K) (c : Fin r → ℕ) :
    v (∏ j, G j ^ c j) = ∑ j, c j • v (G j) := by
  classical
  have : ∀ s : Finset (Fin r), v (∏ j ∈ s, G j ^ c j) = ∑ j ∈ s, c j • v (G j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddValuation.map_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, AddValuation.map_pow, ih]
  exact this _

theorem mem_divisorialModule_iff_mul_prod_pow {r : ℕ} (m : ℕ) (ord : Fin r → AddValuation K (WithTop ℤ))
    (V : Set (AddValuation K (WithTop ℤ))) (G : Fin r → K)
    (hG : ∀ i j, ord i (G j) = if i = j then ((m : ℤ) : WithTop ℤ) else 0)
    (hGV : ∀ v ∈ V, ∀ j, v (G j) = 0) (a : Fin r → ℤ) (c : Fin r → ℕ) (f : K) :
    f ∈ divisorialModule ord V a ↔ (∏ j, G j ^ c j) * f ∈ divisorialModule ord V (a + fun i => (m : ℤ) * c i) := by
  have hord : ∀ i, ord i (∏ j, G j ^ c j) = (((m : ℤ) * c i : ℤ) : WithTop ℤ) := by
    intro i
    rw [addValuation_prod_pow]
    simp_rw [hG]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [if_pos rfl, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_comm]
  have hv : ∀ v ∈ V, v (∏ j, G j ^ c j) = 0 := by
    intro v hv
    rw [addValuation_prod_pow]
    simp_rw [hGV v hv, smul_zero, Finset.sum_const_zero]
  simp only [divisorialModule, Set.mem_ofPred_eq, AddValuation.map_mul, Pi.add_apply]
  refine and_congr (forall_congr' fun i => ?_) (forall₂_congr fun v hv' => ?_)
  · rw [hord i, add_comm (((m : ℤ) * c i : ℤ) : WithTop ℤ)]
    generalize (ord i) f = x
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe z => norm_cast; omega
  · rw [hv v hv', zero_add]

end shift

end Foliation.Curves.LocalToGlobal

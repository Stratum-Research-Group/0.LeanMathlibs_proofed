import Mathlib
import LargeCharacteristic.RealValuation
import LargeCharacteristic.Mixed.RealValuationTest

noncomputable section

namespace LargeCharacteristic.Mixed

open LaurentPolynomial

section Level

variable {D : Type*} [CommRing D] {s : ℕ}

def valuativeLevel (z : Fin s → D) (ω : Fin s → ℝ) (a : ℝ) : Ideal D where
  carrier := {g | ∀ v : RealValuation D, v.supp ∈ minimalPrimes D → (∀ h : D, 0 ≤ v h) →
    ∀ r : ℝ, 0 ≤ r → (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
      ((a * r : ℝ) : WithTop ℝ) ≤ v g}
  add_mem' := by
    intro g h hg hh v hv h0 r hr hz
    exact le_trans (le_min (hg v hv h0 r hr hz) (hh v hv h0 r hr hz)) (v.map_add g h)
  zero_mem' := by
    intro v _ _ r _ _
    rw [v.map_zero]
    exact le_top
  smul_mem' := by
    intro c g hg v hv h0 r hr hz
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) (hg v hv h0 r hr hz)

def valuativeMonomialIdeal (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) : Ideal D :=
  Ideal.span {g | ∃ β : Fin s → ℕ, k ≤ ∑ i, n i * β i ∧ g = ∏ i, z i ^ β i}

def valuativeReesAlgebra (z : Fin s → D) (n : Fin s → ℕ) : Subalgebra D D[T;T⁻¹] :=
  Algebra.adjoin D (insert (T 1) (Set.range fun i => C (z i) * T (-(n i : ℤ))))

private theorem vl_monomialIdeal_anti (z : Fin s → D) (n : Fin s → ℕ) {a b : ℕ} (h : a ≤ b) :
    valuativeMonomialIdeal z n b ≤ valuativeMonomialIdeal z n a :=
  Ideal.span_mono fun _ ⟨β, hβ, hg⟩ => ⟨β, h.trans hβ, hg⟩

private theorem vl_monomialIdeal_zero (z : Fin s → D) (n : Fin s → ℕ) :
    valuativeMonomialIdeal z n 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, by simp, by simp⟩)

private theorem vl_monomialIdeal_mul (z : Fin s → D) (n : Fin s → ℕ) (a b : ℕ) :
    valuativeMonomialIdeal z n a * valuativeMonomialIdeal z n b ≤
      valuativeMonomialIdeal z n (a + b) := by
  rw [valuativeMonomialIdeal, valuativeMonomialIdeal, Ideal.span_mul_span']
  apply Ideal.span_mono
  rintro _ ⟨x, ⟨β, hβ, rfl⟩, y, ⟨γ, hγ, rfl⟩, rfl⟩
  refine ⟨β + γ, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    omega
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem vl_mul_mem_monomialIdeal (z : Fin s → D) (n : Fin s → ℕ) {a b c : ℕ}
    (hc : c ≤ a + b) {x y : D} (hx : x ∈ valuativeMonomialIdeal z n a)
    (hy : y ∈ valuativeMonomialIdeal z n b) : x * y ∈ valuativeMonomialIdeal z n c :=
  vl_monomialIdeal_anti z n hc (vl_monomialIdeal_mul z n a b (Ideal.mul_mem_mul hx hy))

private theorem vl_le_monomial (z : Fin s → D) (n : Fin s → ℕ) (v : RealValuation D) {r : ℝ}
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) (β : Fin s → ℕ) (S : Finset (Fin s)) :
    (((∑ i ∈ S, (n i * β i : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (∏ i ∈ S, z i ^ β i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
      WithTop.coe_add]
    refine add_le_add ?_ ih
    have h1 : ((((n j * β j : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) = β j • (((n j : ℝ) * r : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    exact nsmul_le_nsmul_right (hz j) _

private theorem vl_le_of_mem_monomialIdeal (z : Fin s → D) (n : Fin s → ℕ) (v : RealValuation D)
    (h0 : ∀ h : D, 0 ≤ v h) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) {a : ℕ} {c : D}
    (hc : c ∈ valuativeMonomialIdeal z n a) : (((a : ℝ) * r : ℝ) : WithTop ℝ) ≤ v c := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    refine le_trans ?_ (vl_le_monomial z n v hz β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast hβ
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (le_min hx hy) (v.map_add x y)
  | smul c x _ hx =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hx

private theorem vl_mem_of_equation (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D) {m : ℕ}
    {c : ℕ → D} (hc : ∀ l, c l ∈ valuativeMonomialIdeal z n (l * k))
    (heq : g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0) :
    g ∈ valuativeLevel z (fun i => (n i : ℝ)) k := by
  intro v hv h0 r hr hz
  by_contra hlt
  push Not at hlt
  have hgt : v g ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hgt
  rw [← ht] at hlt
  have htk : t < k * r := by exact_mod_cast hlt
  have hsum : ((m * t : ℝ) : WithTop ℝ) < v (∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l)) := by
    refine v.map_lt_sum (WithTop.coe_ne_top) fun l hl => ?_
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.1 hl
    have hcl := vl_le_of_mem_monomialIdeal z n v h0 hr hz (hc l)
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add hcl le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlm' : (l : ℝ) ≤ m := by exact_mod_cast hlm
    push_cast [Nat.cast_sub hlm]
    nlinarith
  have hgm : v (g ^ m) = ((m * t : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have e : g ^ m = -∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) := eq_neg_of_add_eq_zero_left heq
  rw [e, v.map_neg] at hgm
  rw [hgm] at hsum
  exact lt_irrefl _ hsum

private theorem vl_coeff_mem (z : Fin s → D) (n : Fin s → ℕ) {f : D[T;T⁻¹]}
    (hf : f ∈ valuativeReesAlgebra z n) (e : ℤ) :
    f.coeff e ∈ valuativeMonomialIdeal z n (-e).toNat := by
  classical
  induction hf using Algebra.adjoin_induction generalizing e with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [show (-(1 : ℤ)).toNat = 0 from rfl, vl_monomialIdeal_zero]
        trivial
      · exact zero_mem _
    · show (C (z i) * T (-(n i : ℤ))).coeff e ∈ _
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [neg_neg, Int.toNat_natCast]
        apply Ideal.subset_span
        refine ⟨Pi.single i 1, ?_, ?_⟩
        · simp [Pi.single_apply]
        · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          simp
      · exact zero_mem _
  | algebraMap c =>
    rw [← C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [neg_zero, Int.toNat_zero, vl_monomialIdeal_zero]
      trivial
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx e) (hy e)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact Ideal.sum_mem _ fun h _ => vl_mul_mem_monomialIdeal z n (by omega) (hx h) (hy (-h + e))

private theorem vl_T_natCast_mem (z : Fin s → D) (n : Fin s → ℕ) (j : ℕ) :
    (T (j : ℤ) : D[T;T⁻¹]) ∈ valuativeReesAlgebra z n := by
  have h1 : (T 1 : D[T;T⁻¹]) ∈ valuativeReesAlgebra z n :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have := pow_mem h1 j
  rwa [T_pow, mul_one] at this

private theorem vl_gen_mem (z : Fin s → D) (n : Fin s → ℕ) (i : Fin s) :
    C (z i) * T (-(n i : ℤ)) ∈ valuativeReesAlgebra z n :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

private theorem vl_monomial_mem (z : Fin s → D) (n : Fin s → ℕ) (β : Fin s → ℕ)
    (S : Finset (Fin s)) :
    C (∏ i ∈ S, z i ^ β i) * T (-((∑ i ∈ S, n i * β i : ℕ) : ℤ)) ∈ valuativeReesAlgebra z n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have e : C (∏ i ∈ insert j S, z i ^ β i) * T (-((∑ i ∈ insert j S, n i * β i : ℕ) : ℤ)) =
        (C (z j) * T (-(n j : ℤ))) ^ β j *
          (C (∏ i ∈ S, z i ^ β i) * T (-((∑ i ∈ S, n i * β i : ℕ) : ℤ))) := by
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_pow, ← map_pow, T_pow, map_mul,
        Nat.cast_add, neg_add, T_add,
        show ((β j : ℤ) * -(n j : ℤ)) = -((n j * β j : ℕ) : ℤ) by push_cast; ring]
      ring
    rw [e]
    exact mul_mem (pow_mem (vl_gen_mem z n j) _) ih

private theorem vl_C_mul_T_mem (z : Fin s → D) (n : Fin s → ℕ) {d : ℕ} {c : D}
    (hc : c ∈ valuativeMonomialIdeal z n d) :
    C c * T (-(d : ℤ)) ∈ valuativeReesAlgebra z n := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    have e : C (∏ i, z i ^ β i) * T (-(d : ℤ)) =
        (C (∏ i, z i ^ β i) * T (-((∑ i, n i * β i : ℕ) : ℤ))) *
          T (((∑ i, n i * β i - d : ℕ) : ℤ)) := by
      rw [mul_assoc, ← T_add]
      congr 2
      push_cast [Nat.cast_sub hβ]
      ring
    rw [e]
    exact mul_mem (vl_monomial_mem z n β _) (vl_T_natCast_mem z n _)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_mul]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem (by rw [C_eq_algebraMap]; exact Subalgebra.algebraMap_mem _ a) hx

private theorem vl_equation_of_coeffs (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D) {m : ℕ}
    (hm : 1 ≤ m) (d : ℕ → D) (hdm : d m = 1)
    (hd : ∀ j, d j ∈ valuativeMonomialIdeal z n ((m - j) * k))
    (hsum : ∑ j ∈ Finset.range (m + 1), d j * g ^ j = 0) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  classical
  refine ⟨m, fun l => if l ≤ m then d (m - l) else 0, hm, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs with hl
    · have := hd (m - l)
      rwa [Nat.sub_sub_self hl] at this
    · exact zero_mem _
  · rw [Finset.sum_range_succ, hdm, one_mul, add_comm] at hsum
    rw [← hsum]
    congr 1
    refine Finset.sum_nbij' (fun l => m - l) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro l hl
      simp only [Finset.mem_Icc] at *
      omega
    · intro j hj
      simp only [Finset.mem_range] at *
      omega
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      simp [hl.2]

private def vlWeighted (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (F : Polynomial D) (m : ℕ) :
    Prop :=
  F.natDegree ≤ m ∧ F.coeff m = 1 ∧ ∀ j, F.coeff j ∈ valuativeMonomialIdeal z n ((m - j) * k)

private theorem vlWeighted_mul (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) {F G : Polynomial D}
    {m m' : ℕ} (hF : vlWeighted z n k F m) (hG : vlWeighted z n k G m') :
    vlWeighted z n k (F * G) (m + m') := by
  obtain ⟨hFd, hF1, hFc⟩ := hF
  obtain ⟨hGd, hG1, hGc⟩ := hG
  refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add hFd hGd), ?_, fun j => ?_⟩
  · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hFd hGd, hF1, hG1, one_mul]
  · rw [Polynomial.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine vl_mul_mem_monomialIdeal z n ?_ (hFc p.1) (hGc p.2)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem vlWeighted_X (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) :
    vlWeighted z n k Polynomial.X 1 := by
  refine ⟨Polynomial.natDegree_X_le, Polynomial.coeff_X_one, fun j => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [Nat.sub_self, zero_mul, vl_monomialIdeal_zero]
    trivial
  · exact zero_mem _

private theorem vlWeighted_one (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) :
    vlWeighted z n k 1 0 := by
  refine ⟨by simp, Polynomial.coeff_one_zero, fun j => ?_⟩
  rw [Nat.zero_sub, zero_mul, vl_monomialIdeal_zero]
  trivial

private theorem vlWeighted_of_equation (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {c : ℕ → D} (hc : ∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) :
    vlWeighted z n k (Polynomial.X ^ m +
      ∑ l ∈ Finset.Icc 1 m, Polynomial.C (c l) * Polynomial.X ^ (m - l)) m := by
  classical
  refine ⟨?_, ?_, fun j => ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero, add_zero]
    intro l hl
    simp only [Finset.mem_Icc] at hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    refine add_mem ?_ (Ideal.sum_mem _ fun l hl => ?_)
    · rw [Polynomial.coeff_X_pow]
      split_ifs with h
      · subst h
        rw [Nat.sub_self, zero_mul, vl_monomialIdeal_zero]
        trivial
      · exact zero_mem _
    · simp only [Finset.mem_Icc] at hl
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h
        rw [Nat.sub_sub_self hl.2]
        exact hc l
      · exact zero_mem _

private theorem vl_equation_of_vlWeighted (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D)
    {F : Polynomial D} {m : ℕ} (hm : 1 ≤ m) (hF : vlWeighted z n k F m) (hg : F.eval g = 0) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  refine vl_equation_of_coeffs z n k g hm F.coeff hF.2.1 hF.2.2 ?_
  rw [← hg, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hF.1)]

private theorem vl_pow_eq (g : D) (k j : ℕ) :
    (C g * T (-(k : ℤ)) : D[T;T⁻¹]) ^ j = C (g ^ j) * T (-((j * k : ℕ) : ℤ)) := by
  rw [mul_pow, ← map_pow, T_pow]
  congr 2
  push_cast
  ring

private theorem vl_isIntegral_of_equation (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D)
    {m : ℕ} (hm : 1 ≤ m) {c : ℕ → D} (hc : ∀ l, c l ∈ valuativeMonomialIdeal z n (l * k))
    (heq : g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0) :
    IsIntegral (valuativeReesAlgebra z n) (C g * T (-(k : ℤ)) : D[T;T⁻¹]) := by
  have hmem : ∀ l, C (c l) * T (-((l * k : ℕ) : ℤ)) ∈ valuativeReesAlgebra z n :=
    fun l => vl_C_mul_T_mem z n (hc l)
  refine ⟨Polynomial.X ^ m + ∑ l ∈ Finset.Icc 1 m,
    Polynomial.C (⟨_, hmem l⟩ : valuativeReesAlgebra z n) * Polynomial.X ^ (m - l), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := m - 1) fun l hl => ?_)) ?_
    · simp only [Finset.mem_Icc] at hl
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact_mod_cast (by omega : m - 1 < m)
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have hterm : ∀ l ∈ Finset.Icc 1 m,
        algebraMap (valuativeReesAlgebra z n) D[T;T⁻¹] ⟨_, hmem l⟩ *
          (C g * T (-(k : ℤ))) ^ (m - l) = C (c l * g ^ (m - l)) * T (-((m * k : ℕ) : ℤ)) := by
      intro l hl
      simp only [Finset.mem_Icc] at hl
      rw [vl_pow_eq]
      show C (c l) * T _ * (C (g ^ (m - l)) * T _) = _
      rw [map_mul, mul_mul_mul_comm, ← T_add]
      congr 2
      push_cast [Nat.cast_sub hl.2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, vl_pow_eq, ← add_mul, ← map_add,
      heq, map_zero, zero_mul]

private theorem vl_equation_of_sum (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D)
    (p : Polynomial (valuativeReesAlgebra z n)) (hp : p.Monic) (hm : 1 ≤ p.natDegree)
    (hS : ∑ j ∈ Finset.range (p.natDegree + 1),
      ((p.coeff j : valuativeReesAlgebra z n) : D[T;T⁻¹]) *
        AddMonoidAlgebra.single (((p.natDegree - j) * k : ℕ) : ℤ) (g ^ j) = 0) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  classical
  have h0 := congrArg (fun f : D[T;T⁻¹] => f.coeff 0) hS
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, zero_add, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h0
  refine vl_equation_of_coeffs z n k g hm
    (fun j => ((p.coeff j : valuativeReesAlgebra z n) : D[T;T⁻¹]).coeff
      (-(((p.natDegree - j) * k : ℕ) : ℤ))) ?_ (fun j => ?_) h0
  · have h1 : p.coeff p.natDegree = 1 := hp
    simp only [h1, Nat.sub_self, zero_mul, Nat.cast_zero, neg_zero, OneMemClass.coe_one]
    rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · have := vl_coeff_mem z n (p.coeff j).2 (-(((p.natDegree - j) * k : ℕ) : ℤ))
    rwa [neg_neg, Int.toNat_natCast] at this

private theorem vl_equation_of_isIntegral (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) (g : D)
    (h : IsIntegral (valuativeReesAlgebra z n) (C g * T (-(k : ℤ)) : D[T;T⁻¹])) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  rcases subsingleton_or_nontrivial D with hD | hD
  · exact ⟨1, 0, le_rfl, fun _ => zero_mem _, Subsingleton.elim _ _⟩
  obtain ⟨p, hp, hev⟩ := h
  have hm : 1 ≤ p.natDegree := by
    by_contra h0
    have h0' : p.natDegree = 0 := by omega
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0'
    rw [h0', Polynomial.eval₂_one] at hev
    exact one_ne_zero hev
  refine vl_equation_of_sum z n k g p hp hm ?_
  have h1 := congrArg (· * (T (((p.natDegree * k : ℕ) : ℤ)) : D[T;T⁻¹])) hev
  simp only [zero_mul] at h1
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_assoc, single_eq_C_mul_T]
  congr 1
  rw [vl_pow_eq, mul_assoc, ← T_add]
  congr 2
  push_cast [Nat.cast_sub hj']
  ring

private theorem vl_equation_of_mem_domain [IsDomain D] [IsNoetherianRing D] (z : Fin s → D)
    (n : Fin s → ℕ) (k : ℕ) (g : D) (hg : g ∈ valuativeLevel z (fun i => (n i : ℝ)) k) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  classical
  set R := valuativeReesAlgebra z n with hRdef
  have hRfg : R.FG := Subalgebra.fg_def.2
    ⟨_, (Set.finite_range fun i => C (z i) * T (-(n i : ℤ))).insert (T 1), rfl⟩
  have : IsNoetherianRing R := isNoetherianRing_of_fg hRfg
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let T1 : R := ⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let a : R := algebraMap D R g
  have hT1 : T1 ≠ 0 := by
    intro h
    have h2 : (T 1 : D[T;T⁻¹]) = 0 := congrArg Subtype.val h
    exact (isUnit_T 1).ne_zero h2
  have hφT : φ T1 ≠ 0 := (map_ne_zero_iff φ hφ).2 hT1
  let x : K := φ a / φ (T1 ^ k)
  by_cases hx : IsIntegral R x
  · obtain ⟨p, hp, hev⟩ := hx
    have hm : 1 ≤ p.natDegree := by
      by_contra h0
      have h0' : p.natDegree = 0 := by omega
      rw [Polynomial.Monic.natDegree_eq_zero hp] at h0'
      rw [h0', Polynomial.eval₂_one] at hev
      exact one_ne_zero hev
    refine vl_equation_of_sum z n k g p hp hm ?_
    set m := p.natDegree
    have hR0 : ∑ j ∈ Finset.range (m + 1), p.coeff j * (a ^ j * (T1 ^ k) ^ (m - j)) = 0 := by
      apply hφ
      rw [map_zero, map_sum]
      have h1 := congrArg (· * (φ (T1 ^ k)) ^ m) hev
      simp only [zero_mul] at h1
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hφTk : φ (T1 ^ k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hφT
      have key : x ^ j * φ (T1 ^ k) ^ m = φ a ^ j * φ (T1 ^ k) ^ (m - j) := by
        show (φ a / φ (T1 ^ k)) ^ j * _ = _
        rw [div_pow, ← pow_sub_mul_pow (φ (T1 ^ k)) hj', mul_comm (φ (T1 ^ k) ^ (m - j)),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero j hφTk)]
      rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
      congr 1
      exact key.symm
    have hS := congrArg (fun y : R => (y : D[T;T⁻¹])) hR0
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      ZeroMemClass.coe_zero] at hS
    rw [← hS]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have ha : (a : D[T;T⁻¹]) = C g := by rw [C_eq_algebraMap]; rfl
    have hT : (T1 : D[T;T⁻¹]) = T 1 := rfl
    rw [single_eq_C_mul_T, ha, hT, ← map_pow, ← pow_mul, T_pow]
    congr 2
    push_cast
    ring
  · exfalso
    obtain ⟨w, hw0, hwx⟩ := realValuationTest_exists_of_not_isIntegral (A := R) (K := K) hx
    let v : RealValuation D := w.comap (φ.comp (algebraMap D R))
    have hv : ∀ y, v y = w (φ (algebraMap D R y)) := fun y => rfl
    have hinj : Function.Injective (φ.comp (algebraMap D R)) := by
      refine hφ.comp fun y1 y2 h => ?_
      have h2 : ((algebraMap D R y1 : R) : D[T;T⁻¹]).coeff 0 =
          ((algebraMap D R y2 : R) : D[T;T⁻¹]).coeff 0 :=
        congrArg (fun f : R => (f : D[T;T⁻¹]).coeff 0) h
      have hc : ∀ y : D, ((algebraMap D R y : R) : D[T;T⁻¹]).coeff 0 = y := by
        intro y
        show (algebraMap D D[T;T⁻¹] y).coeff 0 = y
        rw [← C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rwa [hc, hc] at h2
    have hsupp : v.supp = ⊥ := by
      ext y
      rw [AddValuation.mem_supp_iff, hv, AddValuation.top_iff, Ideal.mem_bot]
      exact ⟨fun h => hinj (by rw [map_zero]; exact h), fun h => by rw [h, map_zero, map_zero]⟩
    have hvmin : v.supp ∈ minimalPrimes D := by
      rw [hsupp, IsDomain.minimalPrimes_eq_singleton_bot]
      rfl
    have hv0 : ∀ y : D, 0 ≤ v y := fun y => hw0 _
    have hwT : w (φ T1) ≠ ⊤ := (AddValuation.ne_top_iff w).2 hφT
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hwT
    have hr0 : 0 ≤ r := by
      have := hw0 T1
      rw [← hr] at this
      exact_mod_cast this
    have hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i) := by
      intro i
      let gi : R := ⟨C (z i) * T (-(n i : ℤ)), vl_gen_mem z n i⟩
      have e : algebraMap D R (z i) = gi * T1 ^ n i := by
        apply Subtype.ext
        show C (z i) = C (z i) * T (-(n i : ℤ)) * T 1 ^ n i
        rw [T_pow, mul_one, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]
      rw [hv, e, map_mul, map_pow, w.map_mul, w.map_pow, ← hr, ← WithTop.coe_nsmul,
        nsmul_eq_mul]
      have := hw0 gi
      calc (((n i : ℝ) * r : ℝ) : WithTop ℝ) = 0 + (((n i : ℝ) * r : ℝ) : WithTop ℝ) := by
            rw [zero_add]
        _ ≤ _ := add_le_add this le_rfl
    have hgk := hg v hvmin hv0 r hr0 hz
    have ea : φ a = x * φ T1 ^ k := by
      simp only [x]
      rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ hφT)]
    have hvg : v g = w x + (((k : ℝ) * r : ℝ) : WithTop ℝ) := by
      rw [hv, show algebraMap D R g = a from rfl, ea, w.map_mul, w.map_pow, ← hr,
        ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [hvg] at hgk
    have hxt : w x ≠ ⊤ := ne_top_of_lt hwx
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hxt
    rw [← ht] at hgk hwx
    have h1 : t < 0 := by exact_mod_cast hwx
    have h2 : (k : ℝ) * r ≤ t + k * r := by exact_mod_cast hgk
    linarith

private theorem vl_monomialIdeal_map {D' : Type*} [CommRing D'] (f : D →+* D') (z : Fin s → D)
    (n : Fin s → ℕ) (d : ℕ) :
    valuativeMonomialIdeal (fun i => f (z i)) n d = (valuativeMonomialIdeal z n d).map f := by
  rw [valuativeMonomialIdeal, valuativeMonomialIdeal, Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨∏ i, z i ^ β i, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp [map_prod, map_pow]⟩

private theorem vl_equation_of_mem [IsReduced D] [IsNoetherianRing D] (z : Fin s → D)
    (n : Fin s → ℕ) (k : ℕ) (g : D) (hg : g ∈ valuativeLevel z (fun i => (n i : ℝ)) k) :
    ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
      g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  classical
  have hP : ∀ P : Ideal D, ∃ (F : Polynomial D) (m : ℕ), vlWeighted z n k F m ∧
      (P ∈ minimalPrimes D → F.eval g ∈ P) := by
    intro P
    by_cases hPmin : P ∈ minimalPrimes D
    swap
    · exact ⟨1, 0, vlWeighted_one z n k, fun h => absurd h hPmin⟩
    have hPp : P.IsPrime := hPmin.1.1
    let π := Ideal.Quotient.mk P
    have hgP : π g ∈ valuativeLevel (fun i => π (z i)) (fun i => (n i : ℝ)) k := by
      intro v hv h0 r hr hz
      have hv0 : v.supp = ⊥ := by
        rw [IsDomain.minimalPrimes_eq_singleton_bot] at hv
        exact hv
      have hsupp : (v.comap π).supp = P := by
        ext y
        rw [AddValuation.mem_supp_iff]
        show v (π y) = ⊤ ↔ y ∈ P
        rw [← AddValuation.mem_supp_iff, hv0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hg (v.comap π) (by rw [hsupp]; exact hPmin) (fun h => h0 (π h)) r hr hz
    obtain ⟨m, c, hm, hc, heq⟩ :=
      vl_equation_of_mem_domain (fun i => π (z i)) n k (π g) hgP
    have hlift : ∀ l, ∃ c' ∈ valuativeMonomialIdeal z n (l * k), π c' = c l := by
      intro l
      have := hc l
      rw [vl_monomialIdeal_map π z n] at this
      exact (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 this
    choose c' hc' hcc' using hlift
    refine ⟨Polynomial.X ^ m + ∑ l ∈ Finset.Icc 1 m, Polynomial.C (c' l) * Polynomial.X ^ (m - l),
      m, vlWeighted_of_equation z n k hm hc', fun _ => ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [map_add, map_pow, map_sum]
    have e : ∀ l, Ideal.Quotient.mk P (c' l) = c l := hcc'
    simp only [map_mul, map_pow, e]
    exact heq
  choose F m hW hFP using hP
  have hfin := minimalPrimes.finite_of_isNoetherianRing D
  set S := hfin.toFinset with hS
  have hWS : ∀ S' : Finset (Ideal D), vlWeighted z n k (∏ P ∈ S', F P) (∑ P ∈ S', m P) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => simpa using vlWeighted_one z n k
    | insert P S' hP ih =>
      rw [Finset.prod_insert hP, Finset.sum_insert hP]
      exact vlWeighted_mul z n k (hW P) ih
  have hzero : ∏ P ∈ S, (F P).eval g = 0 := by
    have hmem : ∏ P ∈ S, (F P).eval g ∈ sInf (minimalPrimes D) := by
      refine Ideal.mem_sInf.2 fun P0 hP0 => ?_
      have hP0S : P0 ∈ S := (Set.Finite.mem_toFinset _).2 hP0
      rw [← Finset.mul_prod_erase S _ hP0S]
      exact Ideal.mul_mem_right _ _ (hFP P0 hP0)
    have h2 : sInf (minimalPrimes D) = ⊥ := by
      show sInf (Ideal.minimalPrimes (⊥ : Ideal D)) = ⊥
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
    rwa [h2, Ideal.mem_bot] at hmem
  refine vl_equation_of_vlWeighted z n k g (F := Polynomial.X * ∏ P ∈ S, F P)
    (m := 1 + ∑ P ∈ S, m P) (by omega) (vlWeighted_mul z n k (vlWeighted_X z n k) (hWS S)) ?_
  rw [Polynomial.eval_mul, Polynomial.eval_prod, hzero, mul_zero]

theorem valuativeLevel_smul_weights (z : Fin s → D) (ω : Fin s → ℝ) (a : ℝ) {c : ℝ}
    (hc : 0 < c) : valuativeLevel z (c • ω) a = valuativeLevel z ω (a / c) := by
  ext g
  constructor
  · intro hg v hv h0 r hr hz
    have := hg v hv h0 (r / c) (div_nonneg hr hc.le) (fun i => by
      have e : ((c • ω) i * (r / c) : ℝ) = ω i * r := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]
      exact hz i)
    have e : a * (r / c) = a / c * r := by ring
    rwa [e] at this
  · intro hg v hv h0 r hr hz
    have := hg v hv h0 (c * r) (mul_nonneg hc.le hr) (fun i => by
      have e : (ω i * (c * r) : ℝ) = (c • ω) i * r := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact hz i)
    have e : a / c * (c * r) = a * r := by field_simp
    rwa [e] at this

theorem valuativeLevel_eq_iInf (z : Fin s → D) (ω : Fin s → ℝ) (a : ℝ) :
    valuativeLevel z ω a = ⨅ (a' : ℝ) (_ : a' < a), valuativeLevel z ω a' := by
  ext g
  simp only [Submodule.mem_iInf]
  constructor
  · intro hg a' ha' v hv h0 r hr hz
    exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ha'.le hr))
      (hg v hv h0 r hr hz)
  · intro hg v hv h0 r hr hz
    rcases hr.lt_or_eq with hr' | hr'
    · by_contra hlt
      push Not at hlt
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← ht] at hlt
      have hlt' : t < a * r := by exact_mod_cast hlt
      have hb : t / r < a := by rw [div_lt_iff₀ hr']; exact hlt'
      have := hg ((t / r + a) / 2) (by linarith) v hv h0 r hr hz
      rw [← ht, WithTop.coe_le_coe] at this
      have e : (t / r + a) / 2 * r = (t + a * r) / 2 := by field_simp
      rw [e] at this
      linarith
    · subst hr'
      simpa using h0 g

theorem valuativeLevel_iff_isIntegral [IsReduced D] [IsNoetherianRing D] (z : Fin s → D)
    (n : Fin s → ℕ) (k : ℕ) (g : D) :
    g ∈ valuativeLevel z (fun i => (n i : ℝ)) k ↔
      IsIntegral (valuativeReesAlgebra z n) (C g * T (-(k : ℤ)) : D[T;T⁻¹]) := by
  constructor
  · intro h
    obtain ⟨m, c, hm, hc, heq⟩ := vl_equation_of_mem z n k g h
    exact vl_isIntegral_of_equation z n k g hm hc heq
  · intro h
    obtain ⟨m, c, hm, hc, heq⟩ := vl_equation_of_isIntegral z n k g h
    exact vl_mem_of_equation z n k g hc heq

theorem valuativeLevel_iff_equation [IsReduced D] [IsNoetherianRing D] (z : Fin s → D)
    (n : Fin s → ℕ) (k : ℕ) (g : D) :
    g ∈ valuativeLevel z (fun i => (n i : ℝ)) k ↔
      ∃ (m : ℕ) (c : ℕ → D), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
        g ^ m + ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) = 0 := by
  constructor
  · exact vl_equation_of_mem z n k g
  · rintro ⟨m, c, hm, hc, heq⟩
    exact vl_mem_of_equation z n k g hc heq

theorem valuativeLevel_comap_of_faithfullyFlat [IsReduced D] [IsNoetherianRing D]
    {D' : Type*} [CommRing D'] [IsReduced D'] [IsNoetherianRing D'] [Algebra D D']
    [Module.FaithfullyFlat D D'] (z : Fin s → D) (n : Fin s → ℕ) (k : ℕ) :
    (valuativeLevel (fun i => algebraMap D D' (z i)) (fun i => (n i : ℝ)) k).comap
        (algebraMap D D') = valuativeLevel z (fun i => (n i : ℝ)) k := by
  classical
  ext g
  rw [Ideal.mem_comap, valuativeLevel_iff_equation, valuativeLevel_iff_equation]
  set φ := algebraMap D D'
  constructor
  · rintro ⟨m, c', hm, hc', heq'⟩
    let J : Ideal D := Ideal.span {y | ∃ l ∈ Finset.Icc 1 m, ∃ c ∈ valuativeMonomialIdeal z n (l * k),
      y = c * g ^ (m - l)}
    have hIK : ∀ l ∈ Finset.Icc 1 m,
        valuativeMonomialIdeal z n (l * k) * Ideal.span {g ^ (m - l)} ≤ J := by
      intro l hl
      rw [Ideal.mul_le]
      intro i hi y hy
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      exact Ideal.subset_span ⟨l, hl, i * d, Ideal.mul_mem_right _ _ hi, by ring⟩
    have hJ' : φ (g ^ m) ∈ J.map φ := by
      rw [map_pow, eq_neg_of_add_eq_zero_left heq']
      refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
      have h1 := hc' l
      rw [vl_monomialIdeal_map φ z n] at h1
      have h2 : φ g ^ (m - l) ∈ (Ideal.span {g ^ (m - l)}).map φ := by
        rw [← map_pow]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      have h3 := Ideal.mul_mem_mul h1 h2
      rw [← Ideal.map_mul] at h3
      exact Ideal.map_mono (hIK l hl) h3
    have hJ : g ^ m ∈ J := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := D') J]
      exact hJ'
    have hrep : ∀ y ∈ J, ∃ c : ℕ → D, (∀ l, c l ∈ valuativeMonomialIdeal z n (l * k)) ∧
        y = ∑ l ∈ Finset.Icc 1 m, c l * g ^ (m - l) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l0, hl0, c0, hc0, rfl⟩ := hx
        refine ⟨fun l => if l = l0 then c0 else 0, fun l => ?_, ?_⟩
        · dsimp only
          split_ifs with h
          · subst h; exact hc0
          · exact zero_mem _
        · rw [Finset.sum_eq_single l0 (fun b _ hb => by simp [hb]) (fun h => absurd hl0 h)]
          simp
      | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨c1, hc1, rfl⟩ := hx
        obtain ⟨c2, hc2, rfl⟩ := hy
        refine ⟨c1 + c2, fun l => add_mem (hc1 l) (hc2 l), ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Pi.add_apply]
        ring
      | smul a x _ hx =>
        obtain ⟨c1, hc1, rfl⟩ := hx
        refine ⟨fun l => a * c1 l, fun l => Ideal.mul_mem_left _ _ (hc1 l), ?_⟩
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    obtain ⟨c, hc, hgm⟩ := hrep _ hJ
    refine ⟨m, fun l => -c l, hm, fun l => neg_mem (hc l), ?_⟩
    rw [hgm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ => by ring
  · rintro ⟨m, c, hm, hc, heq⟩
    refine ⟨m, fun l => φ (c l), hm, fun l => ?_, ?_⟩
    · rw [vl_monomialIdeal_map φ z n]
      exact Ideal.mem_map_of_mem _ (hc l)
    · have := congrArg φ heq
      rw [map_add, map_pow, map_sum, map_zero] at this
      simpa only [map_mul, map_pow] using this

end Level

end LargeCharacteristic.Mixed

end

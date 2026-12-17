import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits
open NNReal Polynomial

theorem exists_lt_pow_of_lt_one (s : ℝ≥0) (hs : s < 1) (n : ℕ) : ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < 1 ∧ s < ρ ^ n := by
  have hs' : (s : ℝ) < 1 := by exact_mod_cast hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1 / 2, by norm_num, ?_, by simpa using hs⟩
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  · set x : ℝ≥0 := (s + 1) / 2 with hxdef
    have hx1 : x < 1 := by
      rw [← NNReal.coe_lt_coe, hxdef]; push_cast; linarith
    have hsx : s < x := by
      rw [← NNReal.coe_lt_coe, hxdef]; push_cast; linarith
    have hx0 : 0 < x := lt_of_le_of_lt zero_le hsx
    refine ⟨x ^ ((n : ℝ)⁻¹), NNReal.rpow_pos hx0, NNReal.rpow_lt_one hx1 (by positivity), ?_⟩
    rw [NNReal.rpow_inv_natCast_pow x hn.ne']
    exact hsx

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0)

theorem natCast_le_one (n : ℕ) : w (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem eval_le_of_coeff_le (h : K[X]) (x : K) (hx : w x ≤ 1) (B : ℝ≥0) (hB : ∀ j, w (h.coeff j) ≤ B) :
    w (h.eval x) ≤ B := by
  rw [eval_eq_sum_range]
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_pow]
  calc w (h.coeff j) * w x ^ j ≤ B * 1 := mul_le_mul' (hB j) (pow_le_one₀ zero_le hx)
    _ = B := mul_one B

theorem coeff_taylor_neg_one_le (P : K[X]) (B : ℝ≥0) (hB : ∀ j, w (P.coeff j) ≤ B) (i : ℕ) :
    w ((taylor (-1) P).coeff i) ≤ B := by
  rw [taylor_coeff]
  apply eval_le_of_coeff_le w _ _ (by simp)
  intro j
  rw [hasseDeriv_coeff, map_mul]
  calc w (((j + i).choose i : ℕ) : K) * w (P.coeff (j + i)) ≤ 1 * B :=
        mul_le_mul' (natCast_le_one w _) (hB _)
    _ = B := one_mul B

theorem eq_one_of_sub_one_lt_one (x : K) (h : w (x - 1) < 1) : w x = 1 := by
  have := Valuation.map_add_eq_of_lt_left w (x := 1) (y := x - 1) (by simpa using h)
  simpa using this

def oneUnits : Subgroup Kˣ where
  carrier := {a | w ((a : K) - 1) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have e : (a : K) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt w _ ha
    rw [map_mul, eq_one_of_sub_one_lt_one w _ ha, one_mul]; exact hb
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val] at *
    have e : (a : K)⁻¹ - 1 = (a : K)⁻¹ * (1 - a) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ a.ne_zero]
    rw [e, map_mul, map_inv₀, eq_one_of_sub_one_lt_one w _ ha, inv_one, one_mul, Valuation.map_sub_swap]
    exact ha

end

noncomputable def intPolynomialOfCoeffs {J : ℕ} (d : Fin J → ℤ) : ℤ[X] := ∑ k : Fin J, C (d k) * X ^ (k : ℕ)

theorem intPolynomialOfCoeffs_coeff {J : ℕ} (d : Fin J → ℤ) (k : Fin J) : (intPolynomialOfCoeffs d).coeff (k : ℕ) = d k := by
  unfold intPolynomialOfCoeffs
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk
    rw [coeff_C_mul_X_pow, if_neg]
    intro h; exact hk (Fin.ext h.symm)
  · simp

theorem intPolynomialOfCoeffs_eval {J : ℕ} (d : Fin J → ℤ) (N : ℤ) :
    (intPolynomialOfCoeffs d).eval N = ∑ k : Fin J, N ^ (k : ℕ) * d k := by
  unfold intPolynomialOfCoeffs
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem exists_injOn_weighted_sum (J : ℕ) (L : Finset (Fin J → ℤ)) :
    ∃ e : Fin J → ℤ, Set.InjOn (fun l : Fin J → ℤ => ∑ k, e k * l k) (L : Set (Fin J → ℤ)) := by
  classical
  let D := (L ×ˢ L).filter (fun q => q.1 ≠ q.2)
  let R : Finset ℤ := D.biUnion (fun q => (intPolynomialOfCoeffs (q.1 - q.2)).roots.toFinset)
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset R
  refine ⟨fun k => N ^ (k : ℕ), ?_⟩
  intro l hl l' hl' heq
  by_contra hne
  have hq : (l, l') ∈ D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hl, hl'⟩, hne⟩
  have hp0 : intPolynomialOfCoeffs (l - l') ≠ 0 := by
    intro h0
    apply hne
    funext k
    have := intPolynomialOfCoeffs_coeff (l - l') k
    rw [h0, coeff_zero] at this
    have := this.symm
    simp only [Pi.sub_apply] at this
    linarith
  apply hN
  refine Finset.mem_biUnion.2 ⟨(l, l'), hq, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, intPolynomialOfCoeffs_eval]
  simp only at heq
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [heq, sub_self]

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0)

theorem exists_unit_lt_sum_zpow_mul_of_injOn (hval : ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 → ∃ a : K, w a = ρ) {ι : Type*} (L : Finset ι) (c : ι → K)
    (g : ι → ℤ) (hg : Set.InjOn g (L : Set ι)) (l : ι) (hl : l ∈ L) (r : ℝ≥0) (hr : r < w (c l)) :
    ∃ t : Kˣ, w ((t : K) - 1) < 1 ∧ r < w (∑ l' ∈ L, ((t ^ g l' : Kˣ) : K) * c l') := by
  classical
  set m := L.inf' ⟨l, hl⟩ g with hmdef
  let n : ι → ℕ := fun l' => (g l' - m).toNat
  have hn : ∀ l' ∈ L, g l' = m + (n l' : ℤ) := by
    intro l' hl'
    have : m ≤ g l' := Finset.inf'_le g hl'
    simp only [n]
    rw [Int.toNat_of_nonneg (by omega)]; ring
  let Q : K[X] := ∑ l' ∈ L, C (c l') * X ^ n l'
  have hQ : Q.coeff (n l) = c l := by
    simp only [Q]
    rw [finsetSum_coeff, Finset.sum_eq_single l]
    · simp
    · intro l' hl' hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro h
      apply hne
      apply hg hl' hl
      rw [hn l' hl', hn l hl, h]
    · intro h; exact absurd hl h
  let P : K[X] := taylor 1 Q
  have hPQ : taylor (-1) P = Q := by
    simp only [P]; rw [taylor_taylor]; simp
  let s := Finset.range (P.natDegree + 1)
  let Mx : ℝ≥0 := s.sup (fun j => w (P.coeff j))
  have hle : ∀ j, w (P.coeff j) ≤ Mx := by
    intro j
    by_cases hj : j ≤ P.natDegree
    · exact Finset.le_sup (f := fun j => w (P.coeff j)) (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_le
  have hcl : w (c l) ≤ Mx := by
    rw [← hQ, ← hPQ]; exact coeff_taylor_neg_one_le w P Mx hle _
  have hrM : r < Mx := lt_of_lt_of_le hr hcl
  have hM : 0 < Mx := lt_of_le_of_lt zero_le hrM
  have hex : ∃ j, w (P.coeff j) = Mx := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup s Finset.nonempty_range_add_one (fun j => w (P.coeff j))
    exact ⟨j, hj.symm⟩
  set j0 := Nat.find hex with hj0def
  have hj0 : w (P.coeff j0) = Mx := Nat.find_spec hex
  have hmin : ∀ j < j0, w (P.coeff j) < Mx := fun j hj => lt_of_le_of_ne (hle j) (Nat.find_min hex hj)
  set T : ℝ≥0 := max r ((Finset.range j0).sup fun j => w (P.coeff j)) with hTdef
  have hT : T < Mx := by
    apply max_lt hrM
    apply (Finset.sup_lt_iff hM).2
    intro j hj; exact hmin j (Finset.mem_range.1 hj)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_pow_of_lt_one (T / Mx) ((div_lt_one hM).2 hT) j0
  have hTρ : T < Mx * ρ ^ j0 := by
    have := (div_lt_iff₀ hM).1 hρ; rw [mul_comm]; exact this
  obtain ⟨u, hu⟩ := hval ρ hρ0 hρ1
  have hu1 : w u < 1 := hu ▸ hρ1
  have ht1 : w (u + 1) = 1 := by
    have := Valuation.map_add_eq_of_lt_left w (x := 1) (y := u) (by simpa using hu1)
    rw [add_comm]; simpa using this
  have ht0 : u + 1 ≠ 0 := by
    intro h; rw [h, map_zero] at ht1; exact zero_ne_one ht1
  refine ⟨Units.mk0 (u + 1) ht0, by simpa using hu1, ?_⟩
  have hsum : ∑ l' ∈ L, ((Units.mk0 (u + 1) ht0 ^ g l' : Kˣ) : K) * c l' =
      (u + 1) ^ m * Q.eval (u + 1) := by
    simp only [Q]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, hn l' hl', zpow_add₀ ht0, zpow_natCast]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hsum, map_mul, map_zpow₀, ht1, one_zpow, one_mul]
  have hQP : Q.eval (u + 1) = P.eval u := by simp only [P]; rw [taylor_eval]
  rw [hQP, eval_eq_sum_range]
  have hj0s : j0 ∈ s := by
    apply Finset.mem_range.2
    have : P.coeff j0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hj0; exact hM.ne' hj0.symm
    have := le_natDegree_of_ne_zero this
    omega
  rw [← Finset.add_sum_erase s _ hj0s]
  have hlead : w (P.coeff j0 * u ^ j0) = Mx * ρ ^ j0 := by rw [map_mul, map_pow, hj0, hu]
  have hpos : 0 < Mx * ρ ^ j0 := mul_pos hM (pow_pos hρ0 _)
  rw [Valuation.map_add_eq_of_lt_left]
  · rw [hlead]; exact lt_of_le_of_lt (le_max_left _ _) hTρ
  · rw [hlead]
    apply Valuation.map_sum_lt w hpos.ne'
    intro j hj
    have hjne := Finset.ne_of_mem_erase hj
    rw [map_mul, map_pow, hu]
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · calc w (P.coeff j) * ρ ^ j ≤ w (P.coeff j) * 1 :=
            mul_le_mul' le_rfl (pow_le_one₀ zero_le hρ1.le)
        _ = w (P.coeff j) := mul_one _
        _ ≤ T := le_trans (Finset.le_sup (f := fun j => w (P.coeff j)) (Finset.mem_range.2 hlt))
            (le_max_right _ _)
        _ < Mx * ρ ^ j0 := hTρ
    · calc w (P.coeff j) * ρ ^ j ≤ Mx * ρ ^ j := mul_le_mul' (hle j) le_rfl
        _ < Mx * ρ ^ j0 := mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hgt) hM

end

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0)

theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (t : G) (f : ι → ℤ) :
    ∏ k ∈ s, t ^ f k = t ^ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem exists_units_lt_sum_prod_zpow_mul (hval : ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 → ∃ a : K, w a = ρ) (J : ℕ) (L : Finset (Fin J → ℤ))
    (c : (Fin J → ℤ) → K) (l : Fin J → ℤ) (hl : l ∈ L) (r : ℝ≥0) (hr : r < w (c l)) :
    ∃ θ : Fin J → Kˣ, (∀ k, w ((θ k : K) - 1) < 1) ∧
      r < w (∑ l' ∈ L, ((∏ k, θ k ^ l' k : Kˣ) : K) * c l') := by
  obtain ⟨e, he⟩ := exists_injOn_weighted_sum J L
  obtain ⟨t, ht, hsum⟩ := exists_unit_lt_sum_zpow_mul_of_injOn w hval L c (fun l : Fin J → ℤ => ∑ k, e k * l k) he l hl r hr
  refine ⟨fun k => t ^ e k, fun k => (oneUnits w).zpow_mem (show t ∈ oneUnits w from ht) (e k), ?_⟩
  have hp : ∀ l' : Fin J → ℤ, (∏ k, (t ^ e k) ^ l' k : Kˣ) = t ^ (∑ k, e k * l' k) := by
    intro l'
    simp_rw [← zpow_mul]
    exact prod_zpow_eq_zpow_sum _ t _
  simp_rw [hp]
  exact hsum

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits

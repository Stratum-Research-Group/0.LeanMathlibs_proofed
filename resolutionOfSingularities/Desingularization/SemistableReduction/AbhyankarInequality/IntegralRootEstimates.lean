import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup
open Desingularization.SemistableReduction.LocalMonomialization

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem val_eval_le_one (P : Polynomial Ω) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : Ω} (hx : w x ≤ 1) :
    w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem val_eval_lt_one (P : Polynomial Ω) (hP : ∀ i, w (P.coeff i) < 1) {x : Ω} (hx : w x ≤ 1) :
    w (P.eval x) < 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  calc w (P.coeff i) * w x ^ i ≤ w (P.coeff i) * 1 := by gcongr; exact pow_le_one' hx i
    _ < 1 := by rw [mul_one]; exact hP i

theorem val_eval_sub_eval_le_val_sub (P : Polynomial Ω) (hP : ∀ i, w (P.coeff i) ≤ 1) {x y : Ω} (hx : w x ≤ 1)
    (hy : w y ≤ 1) : w (P.eval x - P.eval y) ≤ w (x - y) := by
  rw [eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self _),
    eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self _), ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have h1 : w (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) ≤ 1 := by
    refine w.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hx _) (pow_le_one' hy _)
  calc w (P.coeff i) * (w (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) * w (x - y))
      ≤ 1 * (1 * w (x - y)) := by gcongr; exact hP i
    _ = w (x - y) := by simp

theorem val_coeff_prod_X_sub_C_le_one (s : Multiset Ω) (hs : ∀ r ∈ s, w r ≤ 1) :
    ∀ i, w ((s.map (fun r => X - C r)).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => intro i; simp [coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    intro i
    have ha : w a ≤ 1 := hs a (Multiset.mem_cons_self _ _)
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact ih' i
    · rw [map_mul]; exact mul_le_one' ha (ih' i)

theorem val_coeff_le_one_of_val_roots_le_one [IsAlgClosed Ω] (P : Polynomial Ω) (hm : P.Monic) (hr : ∀ r ∈ P.roots, w r ≤ 1) :
    ∀ i, w (P.coeff i) ≤ 1 := by
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
  exact val_coeff_prod_X_sub_C_le_one _ hr

theorem monic_and_natDegree_eq_of_coeff (R : Polynomial Ω) (t : ℕ) (h1 : R.coeff t = 1) (h0 : ∀ i, t < i → R.coeff i = 0) :
    R.Monic ∧ R.natDegree = t := by
  have hle : R.natDegree ≤ t := natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
    h0 i (by exact_mod_cast hi)
  have heq : R.natDegree = t := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, heq, h1], heq⟩

end Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup

namespace Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem derivative_coeff_mem_and_val_le_one (E : IntermediateField k Ω) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) (Q : Polynomial Ω)
    (hQ : ∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) :
    ∀ i, (derivative Q).coeff i ∈ E ∧ w ((derivative Q).coeff i) ≤ 1 := by
  intro i
  rw [coeff_derivative]
  have hc : ((i : Ω) + 1) = ((i + 1 : ℕ) : Ω) := by push_cast; ring
  rw [hc]
  refine ⟨mul_mem (hQ _).1 (IntermediateField.natCast_mem E _), ?_⟩
  rw [map_mul]; exact mul_le_one' (hQ _).2 (hnat _)

theorem exists_mem_val_sub_lt_one_of_val_derivative_eval_eq_one [IsAlgClosed Ω] (E : IntermediateField k Ω) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) (θ₀ : Ω)
    (hθ : w θ₀ ≤ 1) (hev : w (Q.eval θ₀) < 1) (hD : w ((derivative Q).eval θ₀) = 1) :
    ∃ c ∈ E, w (θ₀ - c) < 1 := by
  have hsp := IsAlgClosed.splits Q
  have hex : ∃ r ∈ Q.roots, w (θ₀ - r) < 1 := by
    by_contra hno
    push Not at hno
    rw [hsp.eval_eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.map_map] at hev
    have : 1 ≤ (Multiset.map (⇑w ∘ fun r => θ₀ - r) Q.roots).prod := by
      apply Multiset.one_le_prod_of_one_le
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hno r hr
    exact absurd hev (not_lt.mpr this)
  obtain ⟨r, hr, hθr⟩ := hex
  have hr1 : w r ≤ 1 := by
    have : r = θ₀ - (θ₀ - r) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le hθ hθr.le)
  have hDi := derivative_coeff_mem_and_val_le_one E hnat Q hQ
  have hDr : w ((derivative Q).eval r) = 1 := by
    rw [← hD]
    apply Valuation.map_eq_of_sub_lt
    rw [hD]
    calc w ((derivative Q).eval r - (derivative Q).eval θ₀) ≤ w (r - θ₀) :=
          val_eval_sub_eval_le_val_sub _ (fun i => (hDi i).2) hr1 hθ
      _ = w (θ₀ - r) := by rw [← w.map_neg, neg_sub]
      _ < 1 := hθr
  have hroot : Q.eval r = 0 := (mem_roots hm.ne_zero).mp hr
  obtain ⟨c, hcE, hc⟩ := hres Q hm hQ r hroot hDr
  refine ⟨c, hcE, ?_⟩
  have : θ₀ - c = (θ₀ - r) + (r - c) := by ring
  rw [this]; exact w.map_add_lt hθr hc

end Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup

namespace Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem natDegree_pos_of_val_eval_lt_one (Q : Polynomial Ω) (hm : Q.Monic) {θ : Ω} (hev : w (Q.eval θ) < 1) :
    0 < Q.natDegree := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h | h
  · rw [hm.natDegree_eq_zero.mp h] at hev; simp at hev
  · exact h

theorem exists_monic_natDegree_lt_of_val_derivative_coeff_eq_one (E : IntermediateField k Ω) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1)
    (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) (θ : Ω)
    (hθ : w θ ≤ 1) (hev : w (Q.eval θ) < 1) (hD : w ((derivative Q).eval θ) < 1)
    (hex : ∃ i, w ((derivative Q).coeff i) = 1) :
    ∃ R : Polynomial Ω, R.Monic ∧ R.natDegree < Q.natDegree ∧
      (∀ i, R.coeff i ∈ E ∧ w (R.coeff i) ≤ 1) ∧ w (R.eval θ) < 1 := by
  classical
  set D := derivative Q with hDdef
  have hDi := derivative_coeff_mem_and_val_le_one E hnat Q hQ
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀le : i₀ ≤ D.natDegree := by
    by_contra h
    rw [coeff_eq_zero_of_natDegree_lt (not_le.mp h)] at hi₀; simp at hi₀
  set t := Nat.findGreatest (fun i => w (D.coeff i) = 1) D.natDegree with ht
  have htv : w (D.coeff t) = 1 := Nat.findGreatest_spec (P := fun i => w (D.coeff i) = 1) hi₀le hi₀
  have htle : t ≤ D.natDegree := Nat.findGreatest_le _
  have hgt : ∀ i, t < i → w (D.coeff i) < 1 := by
    intro i hi
    by_cases hle : i ≤ D.natDegree
    · exact lt_of_le_of_ne (hDi i).2 (Nat.findGreatest_is_greatest hi hle)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hle)]; simp
  have hc0 : D.coeff t ≠ 0 := by intro h; rw [h] at htv; simp at htv
  set T : Polynomial Ω := ∑ i ∈ Finset.range (t + 1), C (D.coeff i) * X ^ i with hT
  have hTc : ∀ n, T.coeff n = if n ≤ t then D.coeff n else 0 := by
    intro n
    simp only [hT, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp
  set R : Polynomial Ω := C (D.coeff t)⁻¹ * T with hR
  have hRc : ∀ n, R.coeff n = (D.coeff t)⁻¹ * (if n ≤ t then D.coeff n else 0) := by
    intro n; rw [hR, coeff_C_mul, hTc]
  obtain ⟨hRm, hRd⟩ := monic_and_natDegree_eq_of_coeff R t (by rw [hRc]; simp [hc0])
    (fun i hi => by rw [hRc]; simp [not_le.mpr hi])
  have hQd : 0 < Q.natDegree := natDegree_pos_of_val_eval_lt_one Q hm hev
  refine ⟨R, hRm, ?_, ?_, ?_⟩
  · rw [hRd]
    exact lt_of_le_of_lt htle (natDegree_derivative_lt (Nat.pos_iff_ne_zero.mp hQd))
  · intro n
    rw [hRc]
    have hwinv : w (D.coeff t)⁻¹ = 1 := by rw [map_inv₀, htv, inv_one]
    split_ifs
    · exact ⟨mul_mem (inv_mem (hDi t).1) (hDi n).1, by rw [map_mul, hwinv, one_mul]; exact (hDi n).2⟩
    · simp
  · have hDT : ∀ n, w ((D - T).coeff n) < 1 := by
      intro n
      rw [coeff_sub, hTc]
      split_ifs with h
      · simp
      · rw [sub_zero]; exact hgt n (not_le.mp h)
    have h1 := val_eval_lt_one (D - T) hDT hθ
    have hTe : T.eval θ = D.eval θ - (D - T).eval θ := by rw [eval_sub]; ring
    have hT1 : w (T.eval θ) < 1 := by
      rw [hTe]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hD h1)
    rw [hR, eval_mul, eval_C, map_mul, map_inv₀, htv, inv_one, one_mul]
    exact hT1

end Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup

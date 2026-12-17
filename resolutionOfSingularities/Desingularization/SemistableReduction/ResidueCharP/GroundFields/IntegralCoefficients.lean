import Mathlib
noncomputable section
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0)

def HasIntegralCoeffs (g : K[X]) : Prop := ∀ i, v (algebraMap K L (g.coeff i)) ≤ 1

variable {v}

lemma valuation_aeval_le_one_of_hasIntegralCoeffs {g : K[X]} (hg : HasIntegralCoeffs v g) {x : L} (hx : v x ≤ 1) : v (aeval x g) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hg i) (pow_le_one' hx i)

lemma valuation_pow_sub_le {x a : L} (hx : v x ≤ 1) (ha : v a ≤ 1) (i : ℕ) : v (x ^ i - a ^ i) ≤ v (x - a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - a ^ (i + 1) = x * (x ^ i - a ^ i) + (x - a) * a ^ i := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' hx ih).trans (by simp)
    · rw [map_mul, map_pow]; exact (mul_le_mul' le_rfl (pow_le_one' ha i)).trans (by simp)

lemma valuation_aeval_sub_le {g : K[X]} (hg : HasIntegralCoeffs v g) {x a : L} (hx : v x ≤ 1) (ha : v a ≤ 1) :
    v (aeval x g - aeval a g) ≤ v (x - a) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro i _
  rw [← smul_sub, Algebra.smul_def, map_mul]
  exact (mul_le_mul' (hg i) (valuation_pow_sub_le hx ha i)).trans (by simp)

lemma exists_monic_hasIntegralCoeffs_aeval_lt_one {x : L} (hx : v x ≤ 1) : ∀ (n : ℕ) (g : K[X]), g.natDegree ≤ n → HasIntegralCoeffs v g →
    (∃ i, v (algebraMap K L (g.coeff i)) = 1) → v (aeval x g) < 1 →
    ∃ h : K[X], h.Monic ∧ HasIntegralCoeffs v h ∧ h.natDegree ≤ g.natDegree ∧ v (aeval x h) < 1 := by
  intro n
  induction n with
  | zero =>
    intro g hn hg ⟨i, hi⟩ hlt
    exfalso
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_le_zero hn
    have hi0 : i = 0 := by
      by_contra h0
      rw [hgC, coeff_C, if_neg h0] at hi
      simp at hi
    subst hi0
    rw [hgC, aeval_C, hi] at hlt
    exact lt_irrefl _ hlt
  | succ n ih =>
    intro g hn hg ⟨i, hi⟩ hlt
    by_cases hl : v (algebraMap K L g.leadingCoeff) = 1
    · have hl0 : g.leadingCoeff ≠ 0 := by
        intro h0; rw [h0] at hl; simp at hl
      refine ⟨C g.leadingCoeff⁻¹ * g, monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl0), ?_,
        natDegree_C_mul_le _ _, ?_⟩
      · intro j
        rw [coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, hl, inv_one, one_mul]
        exact hg j
      · rw [map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, hl, inv_one, one_mul]
        exact hlt
    · have hl' : v (algebraMap K L g.leadingCoeff) < 1 := lt_of_le_of_ne (hg _) hl
      have hine : i ≠ g.natDegree := by
        intro h; apply hl; rw [leadingCoeff, ← h]; exact hi
      have h1 : g.eraseLead.natDegree ≤ n := (eraseLead_natDegree_le g).trans (by omega)
      have h2 : HasIntegralCoeffs v g.eraseLead := by
        intro j
        rw [eraseLead_coeff]
        split_ifs
        · simp
        · exact hg j
      have h3 : v (algebraMap K L (g.eraseLead.coeff i)) = 1 := by
        rw [eraseLead_coeff, if_neg hine]; exact hi
      have h4 : v (aeval x g.eraseLead) < 1 := by
        have e : aeval x g.eraseLead = aeval x g - algebraMap K L g.leadingCoeff * x ^ g.natDegree := by
          have e0 := congrArg (aeval x) (eraseLead_add_C_mul_X_pow g)
          rw [map_add, map_mul, aeval_C, map_pow, aeval_X] at e0
          rw [← e0]; ring
        rw [e]
        refine Valuation.map_sub_lt v hlt ?_
        rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_one' hx _)) (by simpa using hl')
      obtain ⟨h, m1, m2, m3, m4⟩ := ih g.eraseLead h1 h2 ⟨i, h3⟩ h4
      exact ⟨h, m1, m2, m3.trans eraseLead_natDegree_le_aux, m4⟩

lemma exists_eq_C_mul_hasIntegralCoeffs {g : K[X]} (hg : g ≠ 0) : ∃ (c : K) (g₀ : K[X]), c ≠ 0 ∧ g = C c * g₀ ∧ HasIntegralCoeffs v g₀ ∧
    (∃ i, v (algebraMap K L (g₀.coeff i)) = 1) ∧ g₀.natDegree ≤ g.natDegree := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image g.support (fun j => v (algebraMap K L (g.coeff j)))
    (nonempty_support_iff.mpr hg)
  have hc : g.coeff i ≠ 0 := mem_support_iff.mp hi
  have hvc : v (algebraMap K L (g.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; simpa using hc
  refine ⟨g.coeff i, C (g.coeff i)⁻¹ * g, hc, ?_, ?_, ⟨i, ?_⟩, natDegree_C_mul_le _ _⟩
  · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  · intro j
    rw [coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ g.support
    · exact (inv_mul_le_one₀ (pos_iff_ne_zero.mpr hvc)).mpr (hmax j hj)
    · simp [notMem_support_iff.mp hj]
  · rw [coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    exact inv_mul_cancel₀ hvc

lemma exists_root_valuation_sub_lt_one [IsAlgClosed L] {x : L} : ∀ (n : ℕ) (p : L[X]), p.natDegree = n → p.Monic →
    v (p.eval x) < 1 → ∃ a, p.IsRoot a ∧ v (x - a) < 1 := by
  intro n
  induction n with
  | zero =>
    intro p hn hp hlt
    rw [eq_one_of_monic_natDegree_zero hp hn] at hlt
    simp at hlt
  | succ n ih =>
    intro p hn hp hlt
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have e := mul_divByMonic_eq_iff_isRoot.mpr ha
    by_cases hxa : v (x - a) < 1
    · exact ⟨a, ha, hxa⟩
    · have hq : (p /ₘ (X - C a)).Monic := (monic_X_sub_C a).of_mul_monic_left (by rw [e]; exact hp)
      have hd : (p /ₘ (X - C a)).natDegree = n := by
        rw [natDegree_divByMonic p (monic_X_sub_C a), natDegree_X_sub_C, hn]; rfl
      have hlt' : v ((p /ₘ (X - C a)).eval x) < 1 := by
        rw [← e, eval_mul, map_mul] at hlt
        simp only [eval_sub, eval_X, eval_C] at hlt
        by_contra hc
        exact absurd hlt (not_lt.mpr (one_le_mul (not_lt.mp hxa) (not_lt.mp hc)))
      obtain ⟨b, hb, hxb⟩ := ih _ hd hq hlt'
      refine ⟨b, ?_, hxb⟩
      rw [← e, IsRoot.def, eval_mul, hb.eq_zero, mul_zero]

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure

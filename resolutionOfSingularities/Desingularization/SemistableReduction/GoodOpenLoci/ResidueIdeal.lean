import Mathlib

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_algebraMap_le_one_of_nonzero_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (c : k) :
    w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem valuation_aeval_le_one_of_forall_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P : Fin 2 → Ω)
    (hP : ∀ i, w (P i) ≤ 1) (g : MvPolynomial (Fin 2) k) : w (aeval P g) ≤ 1 := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact valuation_algebraMap_le_one_of_nonzero_eq_one w hw c
  | add p q hp hq =>
    rw [map_add]
    exact w.map_add_le hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hP i)

def residueIdeal (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P : Fin 2 → Ω)
    (hP : ∀ i, w (P i) ≤ 1) : Ideal (MvPolynomial (Fin 2) k) where
  carrier := {g | w (aeval P g) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (valuation_aeval_le_one_of_forall_le_one w hw P hP c)) ha

theorem mem_residueIdeal (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P : Fin 2 → Ω)
    (hP : ∀ i, w (P i) ≤ 1) (g : MvPolynomial (Fin 2) k) :
    g ∈ residueIdeal w hw P hP ↔ w (aeval P g) < 1 := Iff.rfl

theorem residueIdeal_isPrime (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P : Fin 2 → Ω)
    (hP : ∀ i, w (P i) ≤ 1) : (residueIdeal w hw P hP).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_residueIdeal]
    simp
  · intro a b hab
    rw [mem_residueIdeal, map_mul, map_mul] at hab
    rw [mem_residueIdeal, mem_residueIdeal]
    by_contra hc
    push Not at hc
    have ha := le_antisymm (valuation_aeval_le_one_of_forall_le_one w hw P hP a) hc.1
    have hb := le_antisymm (valuation_aeval_le_one_of_forall_le_one w hw P hP b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem isIntegral_mk_X_residueIdeal (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P : Fin 2 → Ω)
    (hP : ∀ i, w (P i) ≤ 1) (i : Fin 2) (f : Polynomial k) (hf : f ≠ 0)
    (hfw : w (Polynomial.aeval (P i) f) < 1) :
    IsIntegral k (Ideal.Quotient.mk (residueIdeal w hw P hP) (X i)) := by
  refine IsAlgebraic.isIntegral ⟨f, hf, ?_⟩
  have e1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (residueIdeal w hw P hP)) (X i) f
  rw [Ideal.Quotient.mkₐ_eq_mk] at e1
  rw [e1, Ideal.Quotient.eq_zero_iff_mem, mem_residueIdeal]
  have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval P) (X i) f
  rw [aeval_X] at e2
  rw [← e2]
  exact hfw

theorem finite_quotient_residueIdeal [Finite k] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (P : Fin 2 → Ω) (hP : ∀ i, w (P i) ≤ 1)
    (halg : ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (P i) f) < 1) :
    Finite (MvPolynomial (Fin 2) k ⧸ residueIdeal w hw P hP) := by
  have hint : ∀ g : MvPolynomial (Fin 2) k,
      IsIntegral k (Ideal.Quotient.mk (residueIdeal w hw P hP) g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      obtain ⟨f, hf, hfw⟩ := halg i
      exact hp.mul (isIntegral_mk_X_residueIdeal w hw P hP i f hf hfw)
  have : Algebra.IsIntegral k (MvPolynomial (Fin 2) k ⧸ residueIdeal w hw P hP) :=
    ⟨fun y => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact hint g⟩
  have : Algebra.FiniteType k (MvPolynomial (Fin 2) k ⧸ residueIdeal w hw P hP) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _)
  have : Module.Finite k (MvPolynomial (Fin 2) k ⧸ residueIdeal w hw P hP) :=
    Algebra.IsIntegral.finite
  exact Module.finite_of_finite k

theorem residueIdeal_isMaximal [Finite k] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (P : Fin 2 → Ω) (hP : ∀ i, w (P i) ≤ 1)
    (halg : ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (P i) f) < 1) :
    (residueIdeal w hw P hP).IsMaximal := by
  have := residueIdeal_isPrime w hw P hP
  have := finite_quotient_residueIdeal w hw P hP halg
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

theorem valuation_aeval_sub_aeval_le (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (p : Polynomial k) {x y : Ω}
    (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (Polynomial.aeval x p - Polynomial.aeval y p) ≤ w (x - y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact w.map_add_le hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub,
      ← (Commute.all x y).geom_sum₂_mul, map_mul, map_mul]
    have hS : w (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ 1 := by
      apply Valuation.map_sum_le
      intro i _
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one₀ (by positivity) hx) (pow_le_one₀ (by positivity) hy)
    calc w (algebraMap k Ω c) * (w (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * w (x - y))
        ≤ 1 * (1 * w (x - y)) := by
          gcongr
          exact valuation_algebraMap_le_one_of_nonzero_eq_one w hw c
      _ = w (x - y) := by ring

theorem valuation_sub_lt_one_of_close_aeval (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (p : Polynomial k)
    {x y s t : Ω} (hs : w s ≤ 1) (ht : w t ≤ 1) (h1 : w (x - Polynomial.aeval s p) < 1)
    (h2 : w (y - Polynomial.aeval t p) < 1) (h3 : w (s - t) < 1) : w (x - y) < 1 := by
  have e : x - y = ((x - Polynomial.aeval s p) + (Polynomial.aeval s p - Polynomial.aeval t p)) -
      (y - Polynomial.aeval t p) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (lt_of_le_of_lt (w.map_add _ _)
    (max_lt h1 (lt_of_le_of_lt (valuation_aeval_sub_aeval_le w hw p hs ht) h3))) h2)

theorem one_le_valuation_sub_of_lt_one_of_not_lt_one {x y : Ω} (hx : w x < 1) (hy : ¬ w y < 1) : 1 ≤ w (x - y) := by
  by_contra hc
  push Not at hc
  apply hy
  have e : y = x - (x - y) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hx hc)

theorem exists_ne_zero_forall_exists_aeval_eq {K : Type*} [Field K] [Finite K] [Algebra k K] :
    ∃ γ : K, γ ≠ 0 ∧ ∀ x : K, ∃ a : Polynomial k, Polynomial.aeval γ a = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, g.ne_zero, fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨n, hn⟩ : Units.mk0 x hx ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg _
    refine ⟨Polynomial.X ^ n, ?_⟩
    have hn' : g ^ n = Units.mk0 x hx := hn
    rw [map_pow, Polynomial.aeval_X, ← Units.val_pow_eq_pow_val, hn', Units.val_mk0]

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

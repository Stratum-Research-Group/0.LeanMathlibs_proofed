import Desingularization.SemistableReduction.GoodOpenLoci.FiniteIndexEvalValuation
import Desingularization.SemistableReduction.GoodOpenLoci.IntegralCoeffsValuationEval

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem not_finiteIndex_of_sub_not_mem {G : Type*} [AddCommGroup G] {I H : AddSubgroup G}
    (x : ℕ → G) (hx : ∀ m, x m ∈ I) (hd : ∀ m m', m' < m → x m - x m' ∉ H) :
    ¬ (H.addSubgroupOf I).FiniteIndex := by
  intro hfi
  have : Finite (I ⧸ H.addSubgroupOf I) := AddSubgroup.finite_quotient_of_finiteIndex
  have hinj : Function.Injective
      (fun m : ℕ => (QuotientAddGroup.mk (⟨x m, hx m⟩ : I) : I ⧸ H.addSubgroupOf I)) := by
    intro a b hab
    simp only at hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hab
    have e : ((-(⟨x a, hx a⟩ : I) + ⟨x b, hx b⟩ : I) : G) = x b - x a := by
      push_cast; abel
    rw [e] at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hd b a h hab
    · apply hd a b h
      have := H.neg_mem hab
      rwa [neg_sub] at this
  exact not_injective_infinite_finite _ hinj

theorem aeval_aeval_X (P : Fin 2 → Ω) (j : Fin 2) (g : Polynomial k) :
    aeval P (Polynomial.aeval (X j : MvPolynomial (Fin 2) k) g) = Polynomial.aeval (P j) g := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]

theorem valuation_algebraMap_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (c : k) :
    w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem valuation_aeval_le_one_of_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {z : Ω} (hz : w z ≤ 1)
    (g : Polynomial k) : w (Polynomial.aeval z g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_algebraMap_le_one w hw _) (pow_le_one₀ zero_le hz)

theorem one_lt_valuation_aeval_of_one_lt (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {z : Ω} (hz : 1 < w z)
    (g : Polynomial k) (hg : 0 < g.natDegree) : 1 < w (Polynomial.aeval z g) := by
  have hg0 : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hg
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : w (g.coeff g.natDegree • z ^ g.natDegree) = w z ^ g.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, Polynomial.coeff_natDegree,
      hw _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), one_mul]
  have hz0 : w z ≠ 0 := (zero_lt_one.trans hz).ne'
  have hrest : w (∑ i ∈ Finset.range g.natDegree, g.coeff i • z ^ i) < w z ^ g.natDegree := by
    refine w.map_sum_lt (pow_ne_zero _ hz0) fun i hi => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    calc w (algebraMap k Ω (g.coeff i)) * w z ^ i ≤ 1 * w z ^ i :=
          mul_le_mul_of_nonneg_right (valuation_algebraMap_le_one w hw _) zero_le
      _ = w z ^ i := one_mul _
      _ < w z ^ g.natDegree := pow_lt_pow_right₀ hz (Finset.mem_range.mp hi)
  rw [w.map_add_eq_of_lt_right (hlead ▸ hrest), hlead]
  exact one_lt_pow₀ hz hg.ne'

omit [Field Ω] [Algebra k Ω] in
theorem aeval_X_mul_X_pow_mem (I : Ideal (MvPolynomial (Fin 2) k)) (j : Fin 2) (f : Polynomial k)
    (hfI : Polynomial.aeval (X j : MvPolynomial (Fin 2) k) f ∈ I) (m : ℕ) :
    Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m) ∈ I := by
  rw [map_mul]; exact I.mul_mem_right _ hfI

omit [Field Ω] [Algebra k Ω] in
theorem natDegree_mul_X_pow_sub_X_pow_pos (f : Polynomial k) (hf0 : f ≠ 0) {m m' : ℕ} (h : m' < m) :
    0 < (f * (Polynomial.X ^ m - Polynomial.X ^ m')).natDegree ∧
      f * (Polynomial.X ^ m - Polynomial.X ^ m') ≠ 0 := by
  have hd : (Polynomial.X ^ m - Polynomial.X ^ m' : Polynomial k).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h]
  have hne : (Polynomial.X ^ m - Polynomial.X ^ m' : Polynomial k) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hd]; omega)
  refine ⟨?_, mul_ne_zero hf0 hne⟩
  rw [Polynomial.natDegree_mul hf0 hne, hd]; omega

theorem not_finiteIndex_evalValuationLtOne_of_transcendental (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (Q : Fin 2 → Ω) (j : Fin 2)
    (htr : ∀ f : Polynomial k, f ≠ 0 → w (Polynomial.aeval (Q j) f) = 1)
    (I : Ideal (MvPolynomial (Fin 2) k)) (f : Polynomial k) (hf0 : f ≠ 0)
    (hfI : Polynomial.aeval (X j : MvPolynomial (Fin 2) k) f ∈ I) :
    ¬ ((evalValuationLtOne (k := k) w Q).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex := by
  refine not_finiteIndex_of_sub_not_mem
    (fun m => Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m))
    (fun m => aeval_X_mul_X_pow_mem I j f hfI m) ?_
  intro m m' h hmem
  obtain ⟨-, hg0⟩ := natDegree_mul_X_pow_sub_X_pow_pos f hf0 h
  have hmem' : w (aeval Q (Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m)
      - Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m'))) < 1 := hmem
  rw [← map_sub, ← mul_sub, aeval_aeval_X, htr _ hg0] at hmem'
  exact lt_irrefl _ hmem'

theorem not_finiteIndex_evalSubValuationLt_of_one_lt (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P₀ Q : Fin 2 → Ω)
    (hP₀ : ∀ i, w (P₀ i) ≤ 1) (j : Fin 2) (hQj : 1 < w (Q j))
    (I : Ideal (MvPolynomial (Fin 2) k)) (f : Polynomial k) (hf0 : f ≠ 0)
    (hfI : Polynomial.aeval (X j : MvPolynomial (Fin 2) k) f ∈ I)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ ((evalSubValuationLt (k := k) w Q P₀ r hr).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex := by
  refine not_finiteIndex_of_sub_not_mem
    (fun m => Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m))
    (fun m => aeval_X_mul_X_pow_mem I j f hfI m) ?_
  intro m m' h hmem
  obtain ⟨hdeg, -⟩ := natDegree_mul_X_pow_sub_X_pow_pos f hf0 h
  have hmem' : w (aeval Q (Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m)
      - Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m')) -
      aeval P₀ (Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m)
      - Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (f * Polynomial.X ^ m'))) < r := hmem
  rw [← map_sub, ← mul_sub, aeval_aeval_X, aeval_aeval_X] at hmem'
  have hA := one_lt_valuation_aeval_of_one_lt w hw hQj _ hdeg
  have hB := valuation_aeval_le_one_of_le_one w hw (hP₀ j) (f * (Polynomial.X ^ m - Polynomial.X ^ m'))
  rw [w.map_sub_eq_of_lt_left (lt_of_le_of_lt hB hA)] at hmem'
  exact absurd (hmem'.trans_le hr1) (not_lt.mpr hA.le)

theorem not_finiteIndex_evalSubValuationLt_of_branch [Finite k] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P₀ Q : Fin 2 → Ω)
    (hP₀ : ∀ i, w (P₀ i) ≤ 1) (j : Fin 2)
    (htr : ∀ f : Polynomial k, f ≠ 0 → w (Polynomial.aeval (P₀ j) f) = 1)
    (hn0 : w (Q 0 - P₀ 0) < 1) (hn1 : w (Q 1 - P₀ 1) < 1)
    (hbr : w (Q 1 - P₀ 1) ≤ w (Q 0 - P₀ 0))
    (r : ℝ≥0) (hr : 0 < r) (hrQ : r ≤ w (Q 0 - P₀ 0))
    (I : Ideal (MvPolynomial (Fin 2) k)) (f : Polynomial k) (hf0 : f ≠ 0)
    (hfI : Polynomial.aeval (X j : MvPolynomial (Fin 2) k) f ∈ I) :
    ¬ ((evalSubValuationLt (k := k) w Q P₀ r hr).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex := by
  obtain ⟨p, hchar⟩ := CharP.exists k
  have := hchar
  have hp : p.Prime := CharP.char_is_prime k p
  have : Fact p.Prime := ⟨hp⟩
  have hQ : ∀ i, w (Q i) ≤ 1 := by
    intro i
    have e : Q i = P₀ i + (Q i - P₀ i) := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le (hP₀ i) ?_)
    fin_cases i
    · exact hn0.le
    · exact hn1.le
  have hev : ∀ (P : Fin 2 → Ω) (q : MvPolynomial (Fin 2) k),
      eval P (map (algebraMap k Ω) q) = aeval P q := fun P q => by
    rw [aeval_def, eval₂_eq_eval_map]
  refine not_finiteIndex_of_sub_not_mem
    (fun m => X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) ((f * Polynomial.X ^ m) ^ p))
    ?_ ?_
  · intro m
    show _ ∈ I
    refine I.mul_mem_left _ ?_
    rw [map_pow]
    exact I.pow_mem_of_mem (aeval_X_mul_X_pow_mem I j f hfI m) p hp.pos
  intro m m' h hmem
  obtain ⟨-, hg0⟩ := natDegree_mul_X_pow_sub_X_pow_pos f hf0 h
  have hdiff : X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) ((f * Polynomial.X ^ m) ^ p) -
      X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) ((f * Polynomial.X ^ m') ^ p) =
      X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k)
        ((f * (Polynomial.X ^ m - Polynomial.X ^ m')) ^ p) := by
    rw [← mul_sub, ← map_sub, ← sub_pow_char, ← mul_sub]
  have hmem' : w (aeval Q (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k)
        ((f * (Polynomial.X ^ m - Polynomial.X ^ m')) ^ p)) -
      aeval P₀ (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k)
        ((f * (Polynomial.X ^ m - Polynomial.X ^ m')) ^ p))) < r := by
    rw [← hdiff]; exact hmem
  generalize hh : f * (Polynomial.X ^ m - Polynomial.X ^ m') = h0 at hmem' hg0
  have hGd : ∀ i, pderiv i (Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) = 0 := by
    intro i
    rw [map_pow, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hd0 : pderiv 0 (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p) := by
    rw [Derivation.leibniz, hGd, pderiv_X_self]; simp
  have hd1 : pderiv 1 (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) = 0 := by
    rw [Derivation.leibniz, hGd, pderiv_X_of_ne (by decide)]; simp
  have ht := valuation_taylor_remainder_le_sq w (hasIntegralCoeffs_map_algebraMap w hw
    (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p))) hP₀ hQ
  simp only [pderiv_map, hev, hd0, hd1, map_zero, zero_mul, add_zero, aeval_aeval_X] at ht
  have hu : w (Polynomial.aeval (P₀ j) (h0 ^ p)) = 1 := htr _ (pow_ne_zero _ hg0)
  rw [max_eq_left hbr] at ht
  have hδ0 : 0 < w (Q 0 - P₀ 0) := hr.trans_le hrQ
  have hlt : w (Q 0 - P₀ 0) ^ 2 < w (Polynomial.aeval (P₀ j) (h0 ^ p) * (Q 0 - P₀ 0)) := by
    rw [map_mul, hu, one_mul, sq]
    exact mul_lt_of_lt_one_left hδ0 hn0
  have e : aeval Q (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) -
      aeval P₀ (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) =
      (aeval Q (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) -
        aeval P₀ (X 0 * Polynomial.aeval (X j : MvPolynomial (Fin 2) k) (h0 ^ p)) -
        Polynomial.aeval (P₀ j) (h0 ^ p) * (Q 0 - P₀ 0)) +
      Polynomial.aeval (P₀ j) (h0 ^ p) * (Q 0 - P₀ 0) := by ring
  rw [e, w.map_add_eq_of_lt_right (lt_of_le_of_lt ht hlt), map_mul, hu, one_mul] at hmem'
  exact absurd hrQ (not_le.mpr hmem')

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.MonomialDivisibility
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : MonomialChart w K)

def ParameterDvd (i : Fin C.r) (f : Ω) : Prop := ∃ a ∈ C.R, f = a * C.x i

theorem memIdealSpan_singleton_iff_parameterDvd (i : Fin C.r) (f : Ω) :
    MemIdealSpan C.R (fun j : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)) => C.params j) f ↔ ParameterDvd C i f := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a ⟨Sum.inl i, Finset.mem_singleton_self _⟩, ha _, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl

theorem parameterDvd_or_of_parameterDvd_mul (hC : CoordinateIdealsPrime k Ω w) {i : Fin C.r} {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : ParameterDvd C i (f * g)) : ParameterDvd C i f ∨ ParameterDvd C i g := by
  have := (hC K C {Sum.inl i}).1 f hf g hg
  rw [memIdealSpan_singleton_iff_parameterDvd, memIdealSpan_singleton_iff_parameterDvd, memIdealSpan_singleton_iff_parameterDvd] at this
  exact this h

theorem not_parameterDvd_monomialCoordinate_of_ne (hC : CoordinateIdealsPrime k Ω w) {i j : Fin C.r} (hij : j ≠ i) : ¬ ParameterDvd C i (C.x j) := by
  have := (hC K C {Sum.inl i}).2 (Sum.inl j) (by simpa using hij)
  rw [memIdealSpan_singleton_iff_parameterDvd] at this
  exact this

theorem not_parameterDvd_one (i : Fin C.r) : ¬ ParameterDvd C i 1 := by
  rintro ⟨a, ha, h⟩
  have h1 := congrArg w h
  rw [map_one, map_mul] at h1
  have hlt : w a * w (C.x i) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by simp) (C.valuation_le_one ha)) (C.x_mem i).2
  exact hlt.ne h1.symm

theorem parameterDvd_mul_left {i : Fin C.r} {f : Ω} (g : Ω) (hg : g ∈ C.R) (h : ParameterDvd C i f) : ParameterDvd C i (g * f) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨g * a, mul_mem hg ha, by ring⟩

theorem ne_zero_and_parameterDvd_of_parameterDvd_pow (hC : CoordinateIdealsPrime k Ω w) {i j : Fin C.r} (n : ℕ) (h : ParameterDvd C i (C.x j ^ n)) :
    n ≠ 0 ∧ ParameterDvd C i (C.x j) := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h (not_parameterDvd_one C i)
  | succ n ih =>
    refine ⟨n.succ_ne_zero, ?_⟩
    rw [pow_succ] at h
    rcases parameterDvd_or_of_parameterDvd_mul C hC (pow_mem (C.x_mem j).1 n) (C.x_mem j).1 h with h | h
    · exact (ih h).2
    · exact h

theorem exists_parameterDvd_of_parameterDvd_prod (hC : CoordinateIdealsPrime k Ω w) {i : Fin C.r} (s : Finset (Fin C.r)) (n : Fin C.r → ℕ)
    (h : ParameterDvd C i (∏ j ∈ s, C.x j ^ n j)) : ∃ j ∈ s, n j ≠ 0 ∧ ParameterDvd C i (C.x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h (not_parameterDvd_one C i)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases parameterDvd_or_of_parameterDvd_mul C hC (pow_mem (C.x_mem a).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _) h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, ne_zero_and_parameterDvd_of_parameterDvd_pow C hC _ h⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

theorem exponent_nonneg_of_prod_zpow_mem (hC : CoordinateIdealsPrime k Ω w) (a : Fin C.r → ℤ) (h : (∏ i, C.x i ^ a i) ∈ C.R)
    (i : Fin C.r) : 0 ≤ a i := by
  by_contra hi
  replace hi := lt_of_not_ge hi
  have hpq : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ (a j).toNat) / ∏ j, C.x j ^ (-a j).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (C.monomialCoordinates_ne_zero j)]
    congr 1
    omega
  have hq0 : (∏ j, C.x j ^ (-a j).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoordinates_ne_zero j)
  have hP : (∏ j, C.x j ^ (a j).toNat) = (∏ j, C.x j ^ a j) * ∏ j, C.x j ^ (-a j).toNat := by
    rw [hpq, div_mul_cancel₀ _ hq0]
  have hd : ParameterDvd C i (∏ j, C.x j ^ (a j).toNat) := by
    rw [hP]
    apply parameterDvd_mul_left C _ h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    obtain ⟨n, hn⟩ : ∃ n, (-a i).toNat = n + 1 := ⟨(-a i).toNat - 1, by omega⟩
    rw [hn]
    refine ⟨C.x i ^ n * ∏ j ∈ Finset.univ.erase i, C.x j ^ (-a j).toNat,
      mul_mem (pow_mem (C.x_mem i).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _), ?_⟩
    ring
  obtain ⟨j, -, hj, hdj⟩ := exists_parameterDvd_of_parameterDvd_prod C hC _ _ hd
  by_cases hji : j = i
  · subst hji; omega
  · exact not_parameterDvd_monomialCoordinate_of_ne C hC hji hdj

theorem valuation_left_eq_one_of_valuation_mul_eq_one {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R) (h : w (f * g) = 1) : w f = 1 := by
  rw [map_mul] at h
  refine le_antisymm (C.valuation_le_one hf) ?_
  rw [← h]
  exact mul_le_of_le_one_right (by simp) (C.valuation_le_one hg)

theorem ne_zero_of_valuation_eq_one {e : Ω} (he1 : w e = 1) : e ≠ 0 := fun h0 => by simp [h0] at he1

theorem isMonomial_of_mul_eq_unit_mul_prod_pow (hC : CoordinateIdealsPrime k Ω w) : ∀ (n : ℕ) (f g e : Ω) (a : Fin C.r → ℕ),
    f ∈ C.R → g ∈ C.R → e ∈ C.R → w e = 1 → ∑ i, a i = n → f * g = e * ∏ i, C.x i ^ a i →
    C.IsMonomial f := by
  intro n
  induction n with
  | zero =>
    intro f g e a hf hg he he1 hn h
    have ha : ∀ i, a i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
    simp only [ha, pow_zero, Finset.prod_const_one, mul_one] at h
    exact C.isMonomial_of_valuation_eq_one hf (valuation_left_eq_one_of_valuation_mul_eq_one C hf hg (by rw [h, he1]))
  | succ n ih =>
    intro f g e a hf hg he he1 hn h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      simp [hc] at hn
    classical
    let a' : Fin C.r → ℕ := a - Pi.single i 1
    have haa : a = a' + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [a']; omega
      · simp [a', hj]
    have hsum : ∑ j, a' j = n := by
      have : ∑ j, a j = ∑ j, a' j + 1 := by
        conv_lhs => rw [haa]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib]
        simp
      omega
    have hprod : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ a' j) * C.x i := by
      conv_lhs => rw [haa]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
      simp
    rw [hprod, ← mul_assoc] at h
    have hR' : e * ∏ j, C.x j ^ a' j ∈ C.R := mul_mem he (prod_mem fun j _ => pow_mem (C.x_mem j).1 _)
    rcases parameterDvd_or_of_parameterDvd_mul C hC hf hg ⟨_, hR', h⟩ with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have h' : b * g = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoordinates_ne_zero i)
        rw [← h]; ring
      exact (ih b g e a' hb hg he he1 hsum h').mul (C.isMonomial_monomialCoordinates i)
    · have h' : f * b = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoordinates_ne_zero i)
        rw [← h]; ring
      exact ih f b e a' hf hb he he1 hsum h'

theorem isMonomial_of_isMonomial_mul (hC : CoordinateIdealsPrime k Ω w) {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : C.IsMonomial (f * g)) : C.IsMonomial f := by
  obtain ⟨e, he, he1, a, hfg⟩ := h
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (f * g) by rw [hfg, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one he1)]]
    exact mul_mem (C.inv_mem he he1) (mul_mem hf hg)
  have ha := exponent_nonneg_of_prod_zpow_mem C hC a hmem
  refine isMonomial_of_mul_eq_unit_mul_prod_pow C hC _ f g e (fun i => (a i).toNat) hf hg he he1 rfl ?_
  rw [hfg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_prod_pow_div_mem_of_isMonomial (hC : CoordinateIdealsPrime k Ω w) {b : Ω} (hb : b ∈ C.R) (h : C.IsMonomial b) :
    ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := h
  have e0 := ne_zero_of_valuation_eq_one he1
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (e * ∏ i, C.x i ^ a i) by rw [inv_mul_cancel_left₀ e0]]
    exact mul_mem (C.inv_mem he he1) hb
  have ha := exponent_nonneg_of_prod_zpow_mem C hC a hmem
  refine ⟨∑ i, (a i).toNat, ?_⟩
  have hle : ∀ i, (a i).toNat ≤ ∑ j, (a j).toNat :=
    fun i => Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hP : (∏ i, C.x i ^ a i) = ∏ i, C.x i ^ (a i).toNat :=
    Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]
  have hM0 : (∏ i, C.x i ^ (a i).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoordinates_ne_zero j)
  have hN : (∏ i, C.x i) ^ (∑ j, (a j).toNat) =
      (∏ i, C.x i ^ (∑ j, (a j).toNat - (a i).toNat)) * ∏ i, C.x i ^ (a i).toNat := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hle i)]
  rw [hP, hN, mul_comm e, mul_comm _ e, mul_div_mul_right _ _ hM0, div_eq_mul_inv]
  exact mul_mem (prod_mem fun i _ => pow_mem (C.x_mem i).1 _) (C.inv_mem he he1)

end Desingularization.SemistableReduction.Charts.MonomialDivisibility

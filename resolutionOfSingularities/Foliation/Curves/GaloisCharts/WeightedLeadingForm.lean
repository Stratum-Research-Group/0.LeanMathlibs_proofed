import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.GaloisCharts.WeightedMonomialIdeal

namespace Foliation.Curves.GaloisCharts

open IsLocalRing MvPolynomial

variable {O : Type*} [CommRing O] {n : ℕ} (x : Fin n → O) (w : Fin n → ℕ)

def IsWeightGe (a : ℕ) (φ : MvPolynomial (Fin n) O) : Prop := ∀ s ∈ φ.support, a ≤ Finsupp.weight w s

theorem eval_mem_weightedIdeal_of_isWeightGe {a : ℕ} {φ : MvPolynomial (Fin n) O} (h : IsWeightGe w a φ) : eval x φ ∈ weightedIdeal x w a := by
  rw [φ.as_sum, map_sum]
  refine Ideal.sum_mem _ (fun s hs => ?_)
  rw [eval_monomial]
  exact Ideal.mul_mem_left _ _ (paramMonomial_mem_weightedIdeal x w (h s hs))

theorem mem_weightedIdeal_iff_exists_eval {a : ℕ} {f : O} : f ∈ weightedIdeal x w a ↔ ∃ φ : MvPolynomial (Fin n) O, IsWeightGe w a φ ∧ eval x φ = f := by
  refine ⟨fun hf => ?_, fun ⟨φ, hφ, e⟩ => e ▸ eval_mem_weightedIdeal_of_isWeightGe x w hφ⟩
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨α, hα, rfl⟩ := hz
    refine ⟨monomial α 1, fun s hs => ?_, by rw [eval_monomial, one_mul]⟩
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    exact this ▸ hα
  | zero => exact ⟨0, fun s hs => by simp at hs, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨φ, hφ, rfl⟩ := hf
    obtain ⟨ψ, hψ, rfl⟩ := hg
    refine ⟨φ + ψ, fun s hs => ?_, by rw [map_add]⟩
    rcases Finset.mem_union.1 (support_add hs) with h | h
    · exact hφ s h
    · exact hψ s h
  | smul r f _ hf =>
    obtain ⟨φ, hφ, rfl⟩ := hf
    refine ⟨C r * φ, fun s hs => hφ s ?_, by rw [map_mul, eval_C, smul_eq_mul]⟩
    rw [mem_support_iff] at hs ⊢
    rw [coeff_C_mul] at hs
    intro h0; exact hs (by rw [h0, mul_zero])

theorem isWeightGe_of_isWeightedHomogeneous {a : ℕ} {φ : MvPolynomial (Fin n) O} (h : φ.IsWeightedHomogeneous w a) :
    IsWeightGe w a φ := fun s hs => le_of_eq (h (mem_support_iff.1 hs)).symm

theorem isWeightGe_sub_weightedHomogeneousComponent {a : ℕ} {φ : MvPolynomial (Fin n) O} (h : IsWeightGe w a φ) :
    IsWeightGe w (a + 1) (φ - weightedHomogeneousComponent w a φ) := by
  classical
  intro s hs
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_weightedHomogeneousComponent] at hs
  by_cases hsa : Finsupp.weight w s = a
  · simp [hsa] at hs
  · rw [if_neg hsa, sub_zero] at hs
    have := h s (mem_support_iff.2 hs)
    omega

variable [IsLocalRing O]

theorem eval_mem_weightedIdeal_succ_of_coeff_mem_maximalIdeal (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i)
    {a : ℕ} {φ : MvPolynomial (Fin n) O} (h : φ.IsWeightedHomogeneous w a) (hc : ∀ s, φ.coeff s ∈ maximalIdeal O) :
    eval x φ ∈ weightedIdeal x w (a + 1) := by
  rw [φ.as_sum, map_sum]
  refine Ideal.sum_mem _ (fun s hs => ?_)
  rw [eval_monomial, add_comm]
  exact mul_mem_weightedIdeal_add x w (maximalIdeal_le_weightedIdeal_one x w hspan hw (hc s)) (paramMonomial_mem_weightedIdeal x w (le_of_eq (h (mem_support_iff.1 hs)).symm))

theorem exists_leadingWeightedForm (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i)
    {a : ℕ} {f : O} (hf : f ∈ weightedIdeal x w a) (hf' : f ∉ weightedIdeal x w (a + 1)) :
    ∃ φ : MvPolynomial (Fin n) O, φ.IsWeightedHomogeneous w a ∧ (∃ s, φ.coeff s ∉ maximalIdeal O) ∧
      f - eval x φ ∈ weightedIdeal x w (a + 1) := by
  obtain ⟨ψ, hψ, rfl⟩ := (mem_weightedIdeal_iff_exists_eval x w).1 hf
  refine ⟨weightedHomogeneousComponent w a ψ, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply hf'
    have h1 := eval_mem_weightedIdeal_succ_of_coeff_mem_maximalIdeal x w hspan hw (weightedHomogeneousComponent_isWeightedHomogeneous a ψ) hc
    have h2 := eval_mem_weightedIdeal_of_isWeightGe x w (isWeightGe_sub_weightedHomogeneousComponent w hψ)
    rw [map_sub] at h2
    have := Ideal.add_mem _ h2 h1
    rwa [sub_add_cancel] at this
  · rw [← map_sub]
    exact eval_mem_weightedIdeal_of_isWeightGe x w (isWeightGe_sub_weightedHomogeneousComponent w hψ)

theorem mul_not_mem_weightedIdeal_of_exact_order (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) (hWQ : WeightedGradedIsPolynomial x w)
    {a b : ℕ} {f g : O} (hf : f ∈ weightedIdeal x w a) (hf' : f ∉ weightedIdeal x w (a + 1))
    (hg : g ∈ weightedIdeal x w b) (hg' : g ∉ weightedIdeal x w (b + 1)) : f * g ∉ weightedIdeal x w (a + b + 1) := by
  obtain ⟨φ, hφ, ⟨s, hs⟩, hfφ⟩ := exists_leadingWeightedForm x w hspan hw hf hf'
  obtain ⟨ψ, hψ, ⟨t, ht⟩, hgψ⟩ := exists_leadingWeightedForm x w hspan hw hg hg'
  intro hfg
  have hφa : eval x φ ∈ weightedIdeal x w a := eval_mem_weightedIdeal_of_isWeightGe x w (isWeightGe_of_isWeightedHomogeneous w hφ)
  have hdiff : f * g - eval x (φ * ψ) ∈ weightedIdeal x w (a + b + 1) := by
    have e : f * g - eval x (φ * ψ) = (f - eval x φ) * g + eval x φ * (g - eval x ψ) := by
      rw [map_mul]; ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have := mul_mem_weightedIdeal_add x w hfφ hg
      rwa [show a + 1 + b = a + b + 1 by omega] at this
    · have := mul_mem_weightedIdeal_add x w hφa hgψ
      rwa [show a + (b + 1) = a + b + 1 by omega] at this
  have hev : eval x (φ * ψ) ∈ weightedIdeal x w (a + b + 1) := by
    have := Ideal.sub_mem _ hfg hdiff
    rwa [sub_sub_cancel] at this
  have hc := hWQ (a + b) (φ * ψ) (hφ.mul hψ) hev
  have hmap : (φ * ψ).map (residue O) = 0 := by
    ext u
    rw [coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff]
    exact hc u
  rw [map_mul] at hmap
  rcases mul_eq_zero.1 hmap with h | h
  · apply hs
    have := congrArg (coeff s) h
    rwa [coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff] at this
  · apply ht
    have := congrArg (coeff t) h
    rwa [coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff] at this

end Foliation.Curves.GaloisCharts

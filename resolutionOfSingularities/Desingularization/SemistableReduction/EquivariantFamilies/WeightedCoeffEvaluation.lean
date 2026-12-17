import Desingularization.SemistableReduction.EquivariantFamilies.WeightedCoefficients
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_aeval_le_one (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {σ : Type*} {W : σ → Ω}
    (hW : ∀ l, ‖W l‖ ≤ 1) (g : MvPolynomial σ k) : ‖MvPolynomial.aeval W g‖ ≤ 1 := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa using htriv a
  | add p q hp hq =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.aeval_X, norm_mul]
    exact mul_le_one₀ hp (norm_nonneg _) (hW n)

theorem coeffsMem_sum {R : Subalgebra k Ω} {ι : Type*} (s : Finset ι) {F : ι → Polynomial Ω}
    (h : ∀ i ∈ s, CoeffsMem R (F i)) : CoeffsMem R (∑ i ∈ s, F i) :=
  coeffsMem_iff_mem_lifts.2 (Subsemiring.sum_mem _ fun i hi => coeffsMem_iff_mem_lifts.1 (h i hi))

theorem coeffsMem_pow {R : Subalgebra k Ω} {p : Polynomial Ω} (hp : CoeffsMem R p) (n : ℕ) :
    CoeffsMem R (p ^ n) :=
  coeffsMem_iff_mem_lifts.2 (pow_mem (coeffsMem_iff_mem_lifts.1 hp) n)

theorem norm_eval_lt_one_of_weightedCoeff_lt_one {φ : Polynomial Ω} {r : ℝ} (hr : 0 < r) (h : ∀ i, weightedCoeff φ r i < 1) {u : Ω}
    (hu : ‖u‖ = r) : ‖φ.eval u‖ < 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_lt_of_forall_norm_lt _ _ zero_lt_one fun i _ => ?_
  rw [norm_mul, norm_pow, hu]
  exact h i

theorem exists_isLargestIndexOfWeightOne {φ : Polynomial Ω} {r : ℝ} (hlow : ∀ i, weightedCoeff φ r i ≤ 1)
    (hex : ∃ i, 1 ≤ i ∧ weightedCoeff φ r i = 1) : ∃ i₀, 1 ≤ i₀ ∧ IsLargestIndexOfWeightOne φ r i₀ := by
  classical
  obtain ⟨i, hi1, hi⟩ := hex
  have hin : i ≤ φ.natDegree := by
    by_contra h
    push Not at h
    rw [weightedCoeff, coeff_eq_zero_of_natDegree_lt h, norm_zero, zero_mul] at hi
    exact zero_ne_one hi
  set S := (Finset.range (φ.natDegree + 1)).filter fun j => weightedCoeff φ r j = 1
  have hS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
  refine ⟨S.max' ⟨i, hS⟩, le_trans hi1 (S.le_max' i hS), ⟨hlow, fun j hj => ?_⟩,
    (Finset.mem_filter.1 (S.max'_mem ⟨i, hS⟩)).2⟩
  by_cases hjn : j ≤ φ.natDegree
  · refine lt_of_le_of_ne (hlow j) fun e => ?_
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), e⟩
    exact absurd (S.le_max' j hjS) (not_le.2 hj)
  · push Not at hjn
    rw [weightedCoeff, coeff_eq_zero_of_natDegree_lt hjn, norm_zero, zero_mul]
    exact zero_lt_one

theorem norm_pow_sub_pow_le_norm_sub {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ ‖x - y‖ := by
  have := norm_eval_sub_eval_le_of_norm_coeff_le_one (g := (X : Polynomial Ω) ^ m) (fun i => by
    rw [coeff_X_pow]; split_ifs <;> simp) hx hy
  simpa using this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω]

theorem coe_aeval {σ : Type*} (W : σ → K) (g : MvPolynomial σ k) :
    ((MvPolynomial.aeval W g : K) : Ω) = MvPolynomial.aeval (fun l => (W l : Ω)) g :=
  congrArg (fun φ : MvPolynomial σ k →ₐ[k] Ω => φ g) (MvPolynomial.comp_aeval (R := k) (f := W) K.val)

theorem algHom_eval₂_aeval_eq_eval_map {σ : Type*} (Q' : K →ₐ[k] Ω) (W : σ → K) (hW : ∀ l, Q' (W l) = W l)
    (H : Polynomial (MvPolynomial σ k)) (e : K) :
    Q' (H.eval₂ (MvPolynomial.aeval W).toRingHom e) =
      (H.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval (Q' e) ∧
    ((H.eval₂ (MvPolynomial.aeval W).toRingHom e : K) : Ω) =
      (H.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval (e : Ω) := by
  constructor
  · have h2 : (Q' : K →+* Ω).comp (MvPolynomial.aeval W).toRingHom =
        (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom := RingHom.ext fun g => by
      have := congrArg (fun φ : MvPolynomial σ k →ₐ[k] Ω => φ g)
        (MvPolynomial.comp_aeval (R := k) (f := W) Q')
      simp only [AlgHom.comp_apply] at this
      refine this.trans ?_
      simp only [hW]; rfl
    have := hom_eval₂ H (MvPolynomial.aeval W).toRingHom (Q' : K →+* Ω) e
    rw [h2] at this
    rw [eval_map]
    exact this
  · have h1 : (K.val : K →+* Ω).comp (MvPolynomial.aeval W).toRingHom =
        (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom := RingHom.ext fun g => coe_aeval W g
    have := hom_eval₂ H (MvPolynomial.aeval W).toRingHom (K.val : K →+* Ω) e
    rw [h1] at this
    rw [eval_map]
    exact this

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

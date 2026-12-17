import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt_norm {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : x = (x - y) + y := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h), max_eq_right h.le]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - y) + y := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hy)

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n+1) - y ^ (n+1) = (x - y) * x ^ n + y * (x ^ n - y ^ n) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans_lt ih

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (f g : ι → Ω) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ i, ‖f i - g i‖ < 1) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [e]
    have hF : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hf j
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hF).trans_lt (h i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans_lt ih

theorem norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable {L : IntermediateField k Ω}

theorem norm_eq_one_of_isGaussTuple {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hG.1 i
  rw [← coe_nnnorm, h]
  rfl

theorem norm_le_one_of_mem_sup_adjoin (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) {g : Ω}
    (hg : g ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) : ‖g‖ ≤ 1 := by
  obtain ⟨Q, rfl⟩ := MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hg
  rw [MvPolynomial.eval₂_eq']
  refine norm_sum_le_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have hc : ‖((Q.coeff d : C.R) : Ω)‖ ≤ 1 := by
    have := MonomialElements.nnnorm_le_one_of_mem_chart_ring C (Q.coeff d).2
    rw [← coe_nnnorm]
    exact_mod_cast this
  refine mul_le_one₀ hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow, norm_eq_one_of_isGaussTuple hG i, one_pow]

theorem exists_productChartRing_point_extending (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP : ∀ f : C.R, ‖P f - f‖ < 1) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π' : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing C a) f) = P f) ∧
      (∀ i (f : productChartRing C a), (f : Ω) = a i → π' f = v i) ∧ ∀ f : productChartRing C a, ‖π' f - f‖ < 1 := by
  set B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_chart_ring C hf
  let ιB : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] productChartRing C a := Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B)
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple hG i).le (hv i)
  have hc1 : ∀ c : C.R, ‖(c : Ω)‖ ≤ 1 := fun c => by
    have := MonomialElements.nnnorm_le_one_of_mem_chart_ring C c.2
    rw [← coe_nnnorm]
    exact_mod_cast this
  let φ := MonomialElements.pointOnAdjoin C.R hRL hG P v
  have hdiff : ∀ Q : MvPolynomial (Fin N) C.R,
      ‖eval₂ (P : C.R →+* Ω) v Q - eval₂ (C.R.val : C.R →+* Ω) a Q‖ < 1 := by
    intro Q
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
    have e : (P : C.R →+* Ω) (Q.coeff d) * ∏ i, v i ^ d i - (C.R.val : C.R →+* Ω) (Q.coeff d) * ∏ i, a i ^ d i =
        (P (Q.coeff d) - ((Q.coeff d : C.R) : Ω)) * ∏ i, v i ^ d i
          + ((Q.coeff d : C.R) : Ω) * (∏ i, v i ^ d i - ∏ i, a i ^ d i) := by
      simp only [RingHom.coe_coe, Subalgebra.coe_val]
      ring
    rw [e]
    have hV : ‖∏ i, v i ^ d i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hv1 i)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hV).trans_lt (hP _)
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hc1 _)).trans_lt ?_
      refine norm_prod_sub_prod_lt_one _ _ _ (fun i => ?_) (fun i => ?_) fun i => norm_pow_sub_pow_lt_one (hv1 i) (norm_eq_one_of_isGaussTuple hG i).le (hv i) _
      · rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hv1 i)
      · rw [norm_pow, norm_eq_one_of_isGaussTuple hG i, one_pow]
  have hφB : ∀ g : B, ‖φ g - g‖ < 1 := by
    intro g
    obtain ⟨Q, hQ⟩ := MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v g Q hQ, hQ]
    exact hdiff Q
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have h1' : ‖(h : Ω)‖ = 1 := by
      rw [← coe_nnnorm, h1]
      rfl
    rw [e, zero_sub, norm_neg, h1'] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.C f) (by simp [MonomialElements.evalAtTuple_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.X i) (by simp [MonomialElements.evalAtTuple_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    let gB : B := ⟨g, hg⟩
    let hB : B := ⟨h, hh⟩
    have h0 : h ≠ 0 := by
      intro e
      rw [e, map_zero] at h1
      exact zero_ne_one h1
    have hfe : f * ιB hB = ιB gB := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hn1 : ‖h‖ = 1 := by
      have : ‖h‖₊ = 1 := h1
      rw [← coe_nnnorm, this]
      rfl
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hn1]
      exact norm_eq_of_norm_sub_lt_norm (by rw [hn1]; exact hφB hB)
    have e1 : φ' f * φ hB = φ gB := by
      rw [← hφ', ← hφ', ← map_mul]
      exact congrArg φ' hfe
    have e2 : (f : Ω) * h = g := by rw [hf, div_mul_cancel₀ _ h0]
    have key : (φ' f - f) * (φ hB * h) = (φ gB - g) * h + g * (h - φ hB) := by
      have e3 : ((gB : B) : Ω) = g := rfl
      have e4 : ((hB : B) : Ω) = h := rfl
      linear_combination h * e1 - (φ hB) * e2
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, hφh, hn1, mul_one, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hn1, mul_one]
      exact hφB gB
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_sup_adjoin C hG hg)).trans_lt ?_
      rw [norm_sub_rev]
      exact hφB hB

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

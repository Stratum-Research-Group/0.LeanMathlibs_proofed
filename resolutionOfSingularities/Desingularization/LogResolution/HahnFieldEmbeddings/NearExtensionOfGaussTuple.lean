import Desingularization.LogResolution.HahnFieldEmbeddings.LetterMoveSecondPointMap
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
import Desingularization.LogResolution.StableChartRefinement.BallPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.NearGaussExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebra_apply_ne_zero_of_norm_eq_one (B : Subalgebra k Ω) (φ : centerSubalgebra (normValuation Ω) B →ₐ[k] Ω) (f : centerSubalgebra (normValuation Ω) B)
    (hf : ‖(f : Ω)‖ = 1) : φ f ≠ 0 := by
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B)
  have h0 : h ≠ 0 := by
    intro e
    rw [e, map_zero] at h1
    exact zero_ne_one h1
  have hn1 : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]
    rfl
  have hg1 : ‖g‖₊ = 1 := by
    have e : g = (f : Ω) * h := by rw [hfe, div_mul_cancel₀ _ h0]
    have : ‖g‖ = 1 := by rw [e, norm_mul, hf, hn1, one_mul]
    rw [← NNReal.coe_inj]
    simpa using this
  have g0 : g ≠ 0 := by
    intro e
    rw [e, nnnorm_zero] at hg1
    exact zero_ne_one hg1
  let fi : centerSubalgebra (normValuation Ω) B := ⟨h / g, h, hh, g, hg, hg1, rfl⟩
  have hm : f * fi = 1 := Subtype.ext (by
    show (f : Ω) * (h / g) = 1
    rw [hfe]
    field_simp)
  intro e
  have := congrArg φ hm
  rw [map_mul, e, zero_mul, map_one] at this
  exact zero_ne_one this

variable {L : IntermediateField k Ω}

theorem exists_extension_near_of_isGaussTuple (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (π₀ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hπ : ∀ f, ‖π₀ f‖ ≤ 1)
    (P : C.R →ₐ[k] Ω) (hP : ∀ f : C.R, ‖P f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f)‖ < 1)
    (v : Fin N → Ω) (hv : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1) :
    ∃ π' : centerSubalgebraSupAdjoin C a →ₐ[k] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f) = P f) ∧
      (∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → π' f = v i) ∧ ∀ f, ‖π' f - π₀ f‖ < 1 := by
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_centerRing C hf
  let ιB : B →ₐ[k] centerSubalgebraSupAdjoin C a := Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B)
  let ιR : C.R →+* centerSubalgebraSupAdjoin C a := (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a)).toRingHom
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin k (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  let aR : Fin N → centerSubalgebraSupAdjoin C a := fun i => ⟨a i, MonomialElements.le_centerSubalgebra B (haB i)⟩
  let w : Fin N → Ω := fun i => π₀ (aR i)
  have hw : ∀ i, ‖w i‖ ≤ 1 := fun i => hπ _
  have hvw : ∀ i, ‖v i - w i‖ < 1 := fun i => hv i (aR i) rfl
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hw i) (hvw i)
  let φ := MonomialElements.pointOnAdjoin C.R hRL hG P v
  have hπQ : ∀ (Q : MvPolynomial (Fin N) C.R) (g : centerSubalgebraSupAdjoin C a), (g : Ω) = MonomialElements.evalAt C.R a Q →
      π₀ g = eval₂ ((π₀ : centerSubalgebraSupAdjoin C a →+* Ω).comp ιR) w Q := by
    intro Q g hg
    have e1 : g = eval₂ ιR aR Q := by
      apply Subtype.ext
      rw [hg, MonomialElements.evalAt_apply]
      exact (MvPolynomial.eval₂_comp_left ((centerSubalgebraSupAdjoin C a).val : centerSubalgebraSupAdjoin C a →+* Ω) ιR aR Q).symm
    rw [e1]
    exact MvPolynomial.eval₂_comp_left (π₀ : centerSubalgebraSupAdjoin C a →+* Ω) ιR aR Q
  have hdiff : ∀ Q : MvPolynomial (Fin N) C.R,
      ‖eval₂ (P : C.R →+* Ω) v Q - eval₂ ((π₀ : centerSubalgebraSupAdjoin C a →+* Ω).comp ιR) w Q‖ < 1 := by
    intro Q
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
    set c := Q.coeff d
    have e : (P : C.R →+* Ω) c * ∏ i, v i ^ d i - ((π₀ : centerSubalgebraSupAdjoin C a →+* Ω).comp ιR) c * ∏ i, w i ^ d i =
        (P c - π₀ (ιR c)) * ∏ i, v i ^ d i + π₀ (ιR c) * (∏ i, v i ^ d i - ∏ i, w i ^ d i) := by
      simp only [RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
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
      refine (mul_le_of_le_one_left (norm_nonneg _) (hπ _)).trans_lt ?_
      refine SecondChartExtension.norm_prod_sub_prod_lt_one _ _ _ (fun i => ?_) (fun i => ?_)
        fun i => SecondChartExtension.norm_pow_sub_pow_lt_one (hv1 i) (hw i) (hvw i) _
      · rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hv1 i)
      · rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hw i)
  have hφB : ∀ g : B, ‖φ g - π₀ (ιB g)‖ < 1 := by
    intro g
    obtain ⟨Q, hQ⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v g Q hQ, hπQ Q (ιB g) hQ]
    exact hdiff Q
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have hu : ‖π₀ (ιB h)‖ = 1 := MonomialElements.norm_centerSubalgebra_point_eq_one B π₀ hπ h h.2 h1
    rw [e, zero_sub, norm_neg, hu] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.C f) (by simp [MonomialElements.evalAt_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.X i) (by simp [MonomialElements.evalAt_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B := f.2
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
    have hπh : ‖π₀ (ιB hB)‖ = 1 := MonomialElements.norm_centerSubalgebra_point_eq_one B π₀ hπ h hh h1
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hπh]
      exact SecondChartExtension.norm_eq_of_norm_sub_lt (by rw [hπh]; exact hφB hB)
    have e1 : φ' f * φ hB = φ gB := by
      rw [← hφ', ← hφ', ← map_mul]
      exact congrArg φ' hfe
    have e2 : π₀ f * π₀ (ιB hB) = π₀ (ιB gB) := by rw [← map_mul, hfe]
    have key : (φ' f - π₀ f) * (φ hB * π₀ (ιB hB)) =
        (φ gB - π₀ (ιB gB)) * π₀ (ιB hB) + π₀ (ιB gB) * (π₀ (ιB hB) - φ hB) := by
      linear_combination (π₀ (ιB hB)) * e1 - (φ hB) * e2
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, hφh, hπh, mul_one, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hπh, mul_one]
      exact hφB gB
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hπ _)).trans_lt
        (by rw [norm_sub_rev]; exact hφB hB)

end Desingularization.LogResolution.AdditiveWords.NearGaussExtension

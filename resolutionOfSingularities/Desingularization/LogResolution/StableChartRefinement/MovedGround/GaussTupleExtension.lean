import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_algHom_extension_of_isGaussTuple (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1)
    (P : C.R →ₐ[k] Ω) (θ : ℝ) (hθ : θ < 1)
    (hP : ∀ f : C.R, ‖P f - π (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin C a) f)‖ ≤ θ) :
    ∃ π' : centerSubalgebraSupAdjoin C a →ₐ[k] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin C a) f) = P f) ∧
      (∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → π' f = π f) ∧ ∀ f, ‖π' f - π f‖ ≤ θ := by
  have hθ0 : 0 ≤ θ := by
    have := hP 0
    simpa using (norm_nonneg _).trans this
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => mem_of_mem_centerRing C hf
  let ιB : B →ₐ[k] centerSubalgebraSupAdjoin C a := Subalgebra.inclusion (le_centerSubalgebra B)
  let ιR : C.R →+* centerSubalgebraSupAdjoin C a := (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin C a)).toRingHom
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin k (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  let aR : Fin N → centerSubalgebraSupAdjoin C a := fun i => ⟨a i, le_centerSubalgebra B (haB i)⟩
  let v : Fin N → Ω := fun i => π (aR i)
  have hv : ∀ i, ‖v i‖ ≤ 1 := fun i => hπ _
  let φ := pointOnAdjoin C.R hRL hG P v
  have hπQ : ∀ (Q : MvPolynomial (Fin N) C.R) (g : centerSubalgebraSupAdjoin C a), (g : Ω) = evalAt C.R a Q →
      π g = eval₂ ((π : centerSubalgebraSupAdjoin C a →+* Ω).comp ιR) v Q := by
    intro Q g hg
    have e1 : g = eval₂ ιR aR Q := by
      apply Subtype.ext
      rw [hg, evalAt_apply]
      exact (MvPolynomial.eval₂_comp_left ((centerSubalgebraSupAdjoin C a).val : centerSubalgebraSupAdjoin C a →+* Ω) ιR aR Q).symm
    rw [e1]
    exact MvPolynomial.eval₂_comp_left (π : centerSubalgebraSupAdjoin C a →+* Ω) ιR aR Q
  have hdiff : ∀ Q : MvPolynomial (Fin N) C.R,
      ‖eval₂ (P : C.R →+* Ω) v Q - eval₂ ((π : centerSubalgebraSupAdjoin C a →+* Ω).comp ιR) v Q‖ ≤ θ := by
    intro Q
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hθ0 fun d _ => ?_
    rw [← sub_mul, norm_mul]
    have hpr : ‖∏ i, v i ^ d i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv i)
    refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ?_
    exact hP (Q.coeff d)
  have hφB : ∀ g : B, ‖φ g - π (ιB g)‖ ≤ θ := by
    intro g
    obtain ⟨Q, hQ⟩ := exists_eval₂_eq_of_mem_sup_adjoin C.R a g.2
    rw [pointOnAdjoin_eq_eval₂ C.R hRL hG P v g Q hQ, hπQ Q (ιB g) hQ]
    exact hdiff Q
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have hu : ‖π (ιB h)‖ = 1 := norm_centerSubalgebra_point_eq_one B π hπ h h.2 h1
    rw [e, zero_sub, norm_neg, hu] at h2
    exact absurd (h2.trans_lt hθ) (lt_irrefl _)
  obtain ⟨φ', hφ'⟩ := exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.C f) (by simp [evalAt_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.X i) (by simp [evalAt_apply]), eval₂_X]
    rfl
  · have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    let gB : B := ⟨g, hg⟩
    let hB : B := ⟨h, hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
    have hfe : f * ιB hB = ιB gB := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hπh : ‖π (ιB hB)‖ = 1 := norm_centerSubalgebra_point_eq_one B π hπ h hh h1
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hπh]; exact PointExtension.norm_eq_of_norm_sub_lt (by rw [hπh]; exact (hφB hB).trans_lt hθ)
    have e1 : φ' f * φ hB = φ gB := by rw [← hφ', ← hφ', ← map_mul]; exact congrArg φ' hfe
    have e2 : π f * π (ιB hB) = π (ιB gB) := by rw [← map_mul, hfe]
    have key : (φ' f - π f) * (φ hB * π (ιB hB)) =
        (φ gB - π (ιB gB)) * π (ιB hB) + π (ιB gB) * (π (ιB hB) - φ hB) := by
      linear_combination (π (ιB hB)) * e1 - (φ hB) * e2
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, hφh, hπh, mul_one, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hπh, mul_one]; exact hφB gB
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hπ _)).trans (by rw [norm_sub_rev]; exact hφB hB)

end MonomialElements
end Desingularization.LogResolution.PushedBall

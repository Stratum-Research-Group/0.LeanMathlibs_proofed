import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.BoundaryParameters
import Desingularization.SemistableReduction.GoodOpenLoci.UnitBallPoint
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.OneParameterFlows.BallPoints
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_inUnitBall_valuation_apply_eq_pow [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hP : ExistsUniquePointOfCoordinates k Ω w) (hRg : ChartIsRegularLocalRing k Ω w) (C : MonomialChart w K) (h : C.R)
    (hh : h ∉ Ideal.span (Set.range (boundaryParam C))) :
    ∃ d : ℕ, ∀ τ : Ω, w τ < 1 → supNormBoundaryParam C < w τ ^ d → ∃ Q : C.R →ₐ[k] Ω, InUnitBall w C.R C.x Q ∧
      (∀ i, Q (boundaryParam C i) = C.x i) ∧ w (Q h) = w τ ^ d := by
  classical
  obtain ⟨hreg, -, hm⟩ := hRg K C
  have hy : Ideal.span (Set.range (nonBoundaryParam C)) ≤ IsLocalRing.maximalIdeal C.R := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hm _).2 (C.y_mem j).2
  have hmx : IsLocalRing.maximalIdeal C.R ≤
      Ideal.span (Set.range (boundaryParam C)) ⊔ Ideal.span (Set.range (nonBoundaryParam C)) := by
    intro f hf
    obtain ⟨a, b, ha, hb, e⟩ := C.max_eq f f.2 ((hm f).1 hf)
    have e' : f = ∑ i, (⟨a i, ha i⟩ : C.R) * boundaryParam C i + ∑ j, (⟨b j, hb j⟩ : C.R) * nonBoundaryParam C j := by
      apply Subtype.ext; simp [e, boundaryParam, nonBoundaryParam]
    rw [e']
    exact Submodule.add_mem_sup (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩)
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩)
  obtain ⟨d, a, P, ha, hPh, ⟨β, hβ⟩, rfl⟩ := exists_eq_mem_span_add_eval_isHomogeneous (boundaryParam C) (nonBoundaryParam C) hy hmx h hh
  have hβ1 : w ((P.coeff β : C.R) : Ω) = 1 :=
    le_antisymm (valuation_le_one C _) (not_lt.1 fun hlt => hβ ((hm _).2 hlt))
  set p0 : MvPolynomial (Fin C.c) Ω := P.map C.R.val.toRingHom
  obtain ⟨v, hv1, hv⟩ := exists_valuation_eval_eq_one_of_isAlgClosed p0
    (fun γ => by rw [coeff_map]; exact valuation_le_one C _) β (by rw [coeff_map]; exact hβ1)
  refine ⟨d, fun τ hτ hX => ?_⟩
  obtain ⟨Q, hQb, hQx, hQy⟩ := exists_algHom_inUnitBall_nonBoundaryParam_eq_mul hP C τ hτ v hv1
  refine ⟨Q, hQb, hQx, ?_⟩
  have hQu : w (eval v (P.map Q.toRingHom)) = 1 := by
    refine (w.map_eq_of_sub_lt ?_).trans hv
    rw [hv]
    refine valuation_eval_sub_eval_lt_one w p0 _ (fun γ => ?_) v hv1
    simp only [p0, coeff_map]
    exact hQb.1 _
  have hQP : Q (eval (nonBoundaryParam C) P) = τ ^ d * eval v (P.map Q.toRingHom) := by
    rw [eval_map]
    change Q.toRingHom (eval₂ (RingHom.id _) _ P) = _
    rw [hom_eval₂, ← eval₂_mul_eq_pow_mul_of_isHomogeneous _ _ _ hPh]
    congr 1
    funext j
    simp [hQy]
  have hQa : w (Q a) ≤ supNormBoundaryParam C := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
    rw [map_sum]
    refine (w.map_sum_le fun i _ => ?_)
    rw [map_mul, hQx, map_mul]
    exact mul_le_of_le_one_left' (valuation_apply_le_one_of_close C Q hQb.1 _) |>.trans (valuation_le_supNormBoundaryParam C i)
  rw [map_add, hQP, w.map_add_eq_of_lt_right, map_mul, map_pow, hQu, mul_one]
  rw [map_mul, map_pow, hQu, mul_one]
  exact lt_of_le_of_lt hQa hX

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

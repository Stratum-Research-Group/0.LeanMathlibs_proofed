import Desingularization.SemistableReduction.StableCharts.CoordinateIdeal
import Desingularization.SemistableReduction.StableCharts.ProductChartAlgHom
import Desingularization.SemistableReduction.StableCharts.SeriesPoleToTranslationPole
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (h : ‖y - x‖ < 1) : ‖y‖ ≤ 1 := by
  have e : y = x + (y - x) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx h.le)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ < 1) (h : ‖y - x‖ < 1) : ‖y‖ < 1 := by
  have e : y = x + (y - x) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx h)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  refine le_antisymm (norm_le_one_of_norm_sub_lt_one hx.le h) (not_lt.1 fun hy => ?_)
  have h2 : ‖x - y‖ < 1 := by rw [← norm_neg, neg_sub]; exact h
  have := norm_lt_one_of_norm_sub_lt_one hy h2
  rw [hx] at this; exact lt_irrefl _ this

variable {L : IntermediateField k Ω}

theorem norm_coeff_le_norm_eval₂_of_isGaussTuple (R : Subalgebra k Ω) (M : IntermediateField k Ω) {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) M.val b 1) (Q : R →ₐ[k] Ω) (hQM : ∀ f, Q f ∈ M) (p : MvPolynomial (Fin N) R)
    (d : Fin N →₀ ℕ) : ‖Q (p.coeff d)‖ ≤ ‖eval₂ (Q : R →+* Ω) b p‖ := by
  let ι : R →+* M := (Q : R →+* Ω).codRestrict M.toSubfield fun f => hQM f
  have h := hb.2 (MvPolynomial.map ι p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e : (M.val : M →+* Ω).comp ι = (Q : R →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have h' : ‖Q (p.coeff d)‖₊ ≤ ‖eval₂ (Q : R →+* Ω) b p‖₊ := h
  exact_mod_cast h'

theorem norm_prod_pow_eq_one {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i, b i ^ d i‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hb i, one_pow]

theorem norm_eval₂_le_one_of_norm_coeff_le_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ ≤ 1) : ‖eval₂ Q b p‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]; exact h d

theorem norm_eval₂_lt_one_of_norm_coeff_lt_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ < 1) : ‖eval₂ Q b p‖ < 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]; exact h d

theorem norm_eq_one_of_isGaussTuple {K : IntermediateField k Ω} {Q : K →ₐ[k] Ω} {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) Q b 1) (i : Fin N) : ‖b i‖ = 1 := by
  have h := hb.1 i
  have h2 : ‖b i‖₊ = 1 := h
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2
  simpa using this

theorem exists_algHom_productChartRing_extending (C : MonomialChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, ‖Q f - f‖ < 1) (M : IntermediateField k Ω) (hQM : ∀ f, Q f ∈ M)
    {b : Fin N → Ω} (hb : IsGaussTuple (normValuation Ω) M.val b 1) :
    ∃ π : productChartRing C a →ₐ[k] Ω, (∀ f : C.R, π (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing C a) f) = Q f) ∧
      (∀ l (f : productChartRing C a), (f : Ω) = a l → π f = b l) ∧
      ∀ f : productChartRing C a, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := by
  classical
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_localRing C hf
  have hb1 : ∀ i, ‖b i‖ = 1 := norm_eq_one_of_isGaussTuple hb
  have ha1 : ∀ i, ‖a i‖ = 1 := norm_eq_one_of_isGaussTuple hGa
  have hR1 : ∀ f : C.R, ‖(f : Ω)‖ ≤ 1 := fun f => ScaledCoeffsInChartIffBall.norm_le_one_of_mem_localRing C f.2
  have hQ1 : ∀ f : C.R, ‖Q f‖ ≤ 1 := fun f => norm_le_one_of_norm_sub_lt_one (hR1 f) (hQ f)
  let φ := MonomialElements.pointOnAdjoin C.R hRL hGa Q b
  have key : ∀ p : MvPolynomial (Fin N) C.R, ‖eval₂ (Q : C.R →+* Ω) b p‖ ≤ 1 ∧
      (‖MonomialElements.evalAtTuple C.R a p‖ < 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ < 1) ∧
      (‖MonomialElements.evalAtTuple C.R a p‖ = 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ = 1) := by
    intro p
    have hle := norm_eval₂_le_one_of_norm_coeff_le_one hb1 (Q : C.R →+* Ω) p fun d => hQ1 _
    have hc : ∀ d, ‖((p.coeff d : C.R) : Ω)‖ ≤ ‖MonomialElements.evalAtTuple C.R a p‖ := fun d => by
      have h := MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple C.R hRL hGa p d
      rw [← MonomialElements.evalAtTuple_apply] at h
      exact_mod_cast h
    refine ⟨hle, fun hlt => norm_eval₂_lt_one_of_norm_coeff_lt_one hb1 _ p fun d => norm_lt_one_of_norm_sub_lt_one ((hc d).trans_lt hlt) (hQ _), fun he => ?_⟩
    refine le_antisymm hle ?_
    by_cases hd : ∃ d, ‖((p.coeff d : C.R) : Ω)‖ = 1
    · obtain ⟨d, hd⟩ := hd
      have := norm_coeff_le_norm_eval₂_of_isGaussTuple C.R M hb Q hQM p d
      rw [norm_eq_one_of_norm_sub_lt_one hd (hQ _)] at this
      exact this
    · simp only [not_exists] at hd
      have : ‖MonomialElements.evalAtTuple C.R a p‖ < 1 := by
        rw [MonomialElements.evalAtTuple_apply]
        exact norm_eval₂_lt_one_of_norm_coeff_lt_one ha1 _ p fun d => lt_of_le_of_ne (hR1 _) (hd d)
      exact absurd he this.ne
  have hφB : ∀ g : B, ‖φ g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖φ g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖φ g‖ = 1) := by
    intro g
    obtain ⟨p, hp⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b g p hp, hp]
    exact key p
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h1' : ‖(h : Ω)‖ = 1 := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa using this
    have := (hφB h).2.2 h1'
    rw [e, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_of_map_ne_zero_of_nnnorm_eq_one B φ hφ0
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin k (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨φ', fun f => ?_, fun l f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing C a) f =
        Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b _ (MvPolynomial.C f) (by simp [MonomialElements.evalAtTuple_apply])]
    simp
  · have e : f = Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨a l, haB l⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b _ (MvPolynomial.X l) (by simp [MonomialElements.evalAtTuple_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    have h1' : ‖h‖ = 1 := by
      have h2 : ‖h‖₊ = 1 := h1
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2; simpa using this
    have h0 : h ≠ 0 := by rintro rfl; simp at h1'
    have e : f * Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨h, hh⟩ = Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨g, hg⟩ :=
      Subtype.ext (by
        change (f : Ω) * h = g
        rw [hf, div_mul_cancel₀ _ h0])
    have e2 := congrArg φ' e
    rw [map_mul, hφ', hφ'] at e2
    have hn := (hφB ⟨h, hh⟩).2.2 h1'
    have hfn : ‖φ' f‖ = ‖φ ⟨g, hg⟩‖ := by
      have := congrArg norm e2
      rw [norm_mul, hn, mul_one] at this
      exact this
    rw [hfn]
    refine ⟨(hφB ⟨g, hg⟩).1, fun hlt => (hφB ⟨g, hg⟩).2.1 ?_⟩
    rw [hf, norm_div, h1', div_one] at hlt
    exact hlt

end Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension

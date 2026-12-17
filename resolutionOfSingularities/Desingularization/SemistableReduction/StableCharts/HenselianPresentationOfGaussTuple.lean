import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.HenselianPresentation
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L} [CompleteSpace Ω]

theorem evalPoint_C (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) (c : (Desingularization.restrict (normValuation Ω) L).integer) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s (MvPolynomial.C c) = P (c : L) :=
  Desingularization.SemistableReduction.EquivariantActions.ActionExtension.evalPoint_C _ _ _

theorem hasHenselianPresentation_of_isGaussTuple (H : RadiusHypotheses A z') (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {sg : Fin 1 → Ω}
    (hsg : IsGaussTuple (normValuation Ω) L.val sg 1) {f : L} (hfS : MemCoordinateRing A f) (hf0 : f ≠ 0) : HasHenselianPresentation H f := by
  classical
  obtain ⟨G, hpG, hGf, hG'f⟩ := exists_polynomial_root_derivative_ne_zero A f
  choose p hp using hpG
  have hGS : ∀ n, G.coeff n ∈ axisRing A := fun n => by rw [hp n]; exact aeval_coord_mem_axisRing A (p n)
  have hfS' : f ∈ axisRing A := hfS
  set g' := (Polynomial.derivative G).eval f with hg'
  have hg'S : g' ∈ axisRing A := eval_mem_axisRing A _ (coeff_derivative_mem_axisRing A G hGS) hfS'
  set δL := f * g' with hδL
  have hδS : δL ∈ axisRing A := mul_mem hfS' hg'S
  have hδ0 : δL ≠ 0 := mul_ne_zero hf0 hG'f
  have hfΩ : (f : Ω) ≠ 0 := coe_ne_zero hf0
  have hδΩ : (δL : Ω) ≠ 0 := coe_ne_zero hδ0
  have hδ1 : ‖(δL : Ω)‖ ≤ 1 := norm_le_one_of_mem_localSubalgebra A hδS
  have hf1 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_localSubalgebra A hfS
  have hg'1 : ‖(g' : Ω)‖ ≤ 1 := norm_le_one_of_mem_localSubalgebra A hg'S
  have hδf : ‖(δL : Ω)‖ ≤ ‖(f : Ω)‖ := by
    rw [hδL, MulMemClass.coe_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hg'1
  set ε := ‖(δL : Ω)‖ ^ 2 with hε
  have hδpos : 0 < ‖(δL : Ω)‖ := norm_pos_iff.2 hδΩ
  have hεpos : 0 < ε := by positivity
  have hεδ : ε ≤ ‖(δL : Ω)‖ := by rw [hε, sq]; exact mul_le_of_le_one_left hδpos.le hδ1
  obtain ⟨N, hN⟩ := exists_norm_coeff_mul_norm_pow_lt H hfS hεpos
  set fV : (Desingularization.restrict (normValuation Ω) L).integer := ⟨f, mem_integer_of_norm_le_one hf1⟩ with hfV
  set δV : (Desingularization.restrict (normValuation Ω) L).integer := ⟨δL, mem_integer_of_norm_le_one hδ1⟩ with hδV
  set W := truncatedUnitSeries H hfΩ N with hW
  set α : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer := MvPolynomial.C fV * W with hα
  set β : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer := MvPolynomial.C (fV * δV) with hβ
  set Gtil := liftedPolynomial H hk G.natDegree p with hGtil
  set HH := Gtil.comp (Polynomial.C α + Polynomial.C β * Polynomial.X) with hHH
  have hval : ∀ (P : L →ₐ[k] Ω) (hP : IsOverValuation (normValuation Ω) P) (s : Fin 1 → Ω) (hs : ‖s 0‖ ≤ 1) (t : Ω),
      HH.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) t =
        (G.map (pointAction H P s).toRingHom).eval (P f * Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s W + P f * P δL * t) := by
    intro P hP s hs t
    rw [hHH, Polynomial.eval₂_comp, eval₂_liftedPolynomial_evalPoint H hk G p hp hP hs]
    congr 1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, hα, hβ, map_mul]
    simp only [Desingularization.HenselianFunctions.evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, restrictPoint, RingHom.coe_comp, Function.comp_apply,
      Subring.coe_subtype]
    rfl
  have hOv0 : IsOverValuation (normValuation Ω) L.val := fun y => rfl
  have hsg1 : ∀ i, ‖sg i‖ ≤ 1 := fun i => by rw [norm_eq_one_of_isGaussTuple hsg i]
  set π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint L.val (Desingularization.restrict (normValuation Ω) L).integer) sg with hπ₀
  set act₀ := pointAction H L.val sg with hact₀
  have hcl0 : ‖act₀ f - (f : Ω) * π₀ W‖ < ε := norm_pointAction_sub_mul_truncatedUnitSeries_lt H hOv0 (hsg1 0) hfS hfΩ N hεpos hN
  have hnact : ∀ y : L, ‖act₀ y‖ = ‖(y : Ω)‖ := norm_pointAction H hOv0 hsg1
  have hcoef1 : ∀ n, ‖(G.map act₀.toRingHom).coeff n‖ ≤ 1 := fun n => by
    rw [Polynomial.coeff_map]; change ‖act₀ (G.coeff n)‖ ≤ 1; rw [hnact]; exact norm_le_one_of_mem_localSubalgebra A (hGS n)
  have hcoef1' : ∀ n, ‖((Polynomial.derivative G).map act₀.toRingHom).coeff n‖ ≤ 1 := fun n => by
    rw [Polynomial.coeff_map]; change ‖act₀ ((Polynomial.derivative G).coeff n)‖ ≤ 1; rw [hnact]
    exact norm_le_one_of_mem_localSubalgebra A (coeff_derivative_mem_axisRing A G hGS n)
  have hy1 : ‖(f : Ω) * π₀ W‖ ≤ 1 := by
    have e : (f : Ω) * π₀ W = act₀ f - (act₀ f - f * π₀ W) := by ring
    rw [e]; refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [hnact]; exact hf1
    · exact hcl0.le.trans (hεδ.trans hδ1)
  have hact1 : ‖act₀ f‖ ≤ 1 := by rw [hnact]; exact hf1
  have hπα : π₀ α = (f : Ω) * π₀ W := by rw [hα, map_mul, hπ₀, evalPoint_C]; rfl
  have hc0 : HH.coeff 0 = Gtil.eval α := by
    rw [hHH, coeff_comp_C_add_C_mul_X, Polynomial.taylor_coeff_zero, pow_zero, mul_one]
  have hv0 : π₀ (Gtil.eval α) = (G.map act₀.toRingHom).eval ((f : Ω) * π₀ W) := by
    rw [← Polynomial.eval₂_at_apply, eval₂_liftedPolynomial_evalPoint H hk G p hp hOv0 (hsg1 0), hπα]
  have hb0 : ‖π₀ (HH.coeff 0)‖ < ε := by
    rw [hc0, hv0]
    have hz : (G.map act₀.toRingHom).eval (act₀ f) = 0 := by rw [eval_map_pointAction, hGf, map_zero]
    calc _ = ‖(G.map act₀.toRingHom).eval ((f : Ω) * π₀ W) - (G.map act₀.toRingHom).eval (act₀ f)‖ := by
            rw [hz, sub_zero]
      _ ≤ ‖(f : Ω) * π₀ W - act₀ f‖ := norm_eval_sub_eval_le_of_norm_coeff_le_one _ hcoef1 hy1 hact1
      _ < ε := by rw [norm_sub_rev]; exact hcl0
  have hδδ : ‖integerCoe (δV * δV)‖ = ε := by
    simp only [integerCoe, MulMemClass.coe_mul, norm_mul, hε, sq, hδV]
  have hδδ0 : integerCoe (δV * δV) ≠ 0 := by
    intro h; rw [h, norm_zero] at hδδ; linarith
  obtain ⟨q0, hq0, hq0n⟩ := exists_eq_C_mul_of_norm_coeff_le (δV * δV) hδδ0 (HH.coeff 0)
    (fun d => (norm_coeff_le_evalPoint hsg _ d).trans (hb0.le.trans hδδ.ge))
  have hq0I : q0 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := mem_maximalIdealMvPolynomial_of_norm_coeff_lt_one q0 fun d => by
    have h1 := hq0n d
    have h2 := (norm_coeff_le_evalPoint hsg (HH.coeff 0) d).trans_lt hb0
    rw [hδδ, ← h1] at *
    exact (mul_lt_iff_lt_one_left hεpos).1 h2
  set D1 := (Polynomial.derivative Gtil).eval α with hD1
  have hc1 : HH.coeff 1 = D1 * β := by
    rw [hHH, coeff_comp_C_add_C_mul_X, Polynomial.taylor_coeff_one, pow_one]
  set r1 := MvPolynomial.C fV * D1 - MvPolynomial.C δV with hr1
  have hvD : π₀ D1 = ((Polynomial.derivative G).map act₀.toRingHom).eval ((f : Ω) * π₀ W) := by
    rw [hD1, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map, hGtil,
      liftedPolynomial_map_evalPoint H hk G p hp hOv0 (hsg1 0), Polynomial.derivative_map, hπα]
  have hv1 : π₀ r1 = (f : Ω) * (((Polynomial.derivative G).map act₀.toRingHom).eval ((f : Ω) * π₀ W)) - δL := by
    rw [hr1, RingHom.map_sub, map_mul, hvD, hπ₀, evalPoint_C, evalPoint_C]; rfl
  have hDact : ((Polynomial.derivative G).map act₀.toRingHom).eval (act₀ f) = act₀ g' := eval_map_pointAction H _ _ _ f
  have hb1 : ‖π₀ r1‖ < ‖(δL : Ω)‖ := by
    rw [hv1]
    have e : (f : Ω) * (((Polynomial.derivative G).map act₀.toRingHom).eval ((f : Ω) * π₀ W)) - δL =
        (f : Ω) * ((((Polynomial.derivative G).map act₀.toRingHom).eval ((f : Ω) * π₀ W)) -
          ((Polynomial.derivative G).map act₀.toRingHom).eval (act₀ f)) + (f : Ω) * (act₀ g' - g') := by
      rw [hDact, hδL, MulMemClass.coe_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖(f : Ω)‖ * _ ≤ 1 * ‖(f : Ω) * π₀ W - act₀ f‖ :=
            mul_le_mul hf1 (norm_eval_sub_eval_le_of_norm_coeff_le_one _ hcoef1' hy1 hact1) (norm_nonneg _) zero_le_one
        _ < ε := by rw [one_mul, norm_sub_rev]; exact hcl0
        _ ≤ _ := hεδ
    · rw [norm_mul, hδL, MulMemClass.coe_mul, norm_mul]
      have hfpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hfΩ
      refine mul_lt_mul_of_pos_left ?_ hfpos
      exact norm_pointAction_sub_lt H hOv0 hsg1 hG'f
  have hδV' : integerCoe δV ≠ 0 := hδΩ
  obtain ⟨r2, hr2, hr2n⟩ := exists_eq_C_mul_of_norm_coeff_le δV hδV' r1
    (fun d => (norm_coeff_le_evalPoint hsg _ d).trans hb1.le)
  have hr2I : r2 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := mem_maximalIdealMvPolynomial_of_norm_coeff_lt_one r2 fun d => by
    have h1 := hr2n d
    have h2 := (norm_coeff_le_evalPoint hsg r1 d).trans_lt hb1
    have h3 : ‖integerCoe δV‖ = ‖(δL : Ω)‖ := rfl
    rw [h3, ← h1] at *
    exact (mul_lt_iff_lt_one_left hδpos).1 h2
  have hH1 : HH.coeff 1 = MvPolynomial.C (δV * δV) * (r2 + 1) := by
    have e : MvPolynomial.C fV * D1 = MvPolynomial.C δV * r2 + MvPolynomial.C δV := by
      rw [← hr2, hr1]; ring
    rw [hc1, hβ, map_mul, map_mul]
    linear_combination (MvPolynomial.C δV) * e
  have hdiv : ∀ m, ∃ q, HH.coeff m = MvPolynomial.C (δV * δV) * q := by
    intro m
    match m with
    | 0 => exact ⟨q0, hq0⟩
    | 1 => exact ⟨r2 + 1, hH1⟩
    | m + 2 =>
      refine ⟨(Polynomial.taylor α Gtil).coeff (m + 2) * MvPolynomial.C (fV ^ (m + 2) * δV ^ m), ?_⟩
      rw [hHH, coeff_comp_C_add_C_mul_X, hβ, ← map_pow,
        show (fV * δV) ^ (m + 2) = (δV * δV) * (fV ^ (m + 2) * δV ^ m) by ring, map_mul]
      ring
  obtain ⟨Pol, hPol⟩ := exists_eq_C_mul_of_dvd_coeff HH _ hdiv
  have hCne : (MvPolynomial.C (δV * δV) : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer) ≠ 0 := by
    intro h; rw [MvPolynomial.C_eq_zero] at h
    exact hδδ0 (by rw [h]; rfl)
  have hP0 : Pol.coeff 0 = q0 := by
    have := congrArg (fun q => Polynomial.coeff q 0) hPol
    simp only [Polynomial.coeff_C_mul] at this
    rw [hq0] at this; exact (mul_left_cancel₀ hCne this).symm
  have hP1 : Pol.coeff 1 = r2 + 1 := by
    have := congrArg (fun q => Polynomial.coeff q 1) hPol
    simp only [Polynomial.coeff_C_mul] at this
    rw [hH1] at this; exact (mul_left_cancel₀ hCne this).symm
  have hG0 : Pol.eval 0 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP0]; exact hq0I
  have hu0 : 1 * (Polynomial.derivative Pol).eval 0 - 1 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hP1]
    simp only [Nat.cast_zero, zero_add, mul_one, one_mul, add_sub_cancel_right]
    exact hr2I
  obtain ⟨gf, hgf, hgv⟩ := EquivariantActions.ActionExtension.exists_isHenselianFunctionWithResidue_eval_root (F := Ω) Pol 0 1 hG0 hu0
    (Polynomial.C W + Polynomial.C (MvPolynomial.C δV) * Polynomial.X)
  have hgf1 : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1) gf (MvPolynomial.C 1) := by
    refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem hgf ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero]
    exact truncatedUnitSeries_sub_one_mem_maximalIdeal H hfΩ N
  refine ⟨1, by rw [OneMemClass.coe_one, map_one], gf, hgf1, fun P s hP hs => ?_⟩
  have hOv : IsOverValuation (normValuation Ω) P := fun y => hP y
  have hs0 : ‖s 0‖ ≤ 1 := hs 0
  set π := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s with hπ
  have hPf : P f ≠ 0 := by
    intro h; have := norm_map_of_isOverValuation hOv f; rw [h, norm_zero] at this; exact hfΩ (norm_eq_zero.1 this.symm)
  have hPδ : P δL ≠ 0 := by
    intro h; have := norm_map_of_isOverValuation hOv δL; rw [h, norm_zero] at this; exact hδΩ (norm_eq_zero.1 this.symm)
  have hcl := norm_pointAction_sub_mul_truncatedUnitSeries_lt H hOv hs0 hfS hfΩ N hεpos hN
  set tt₀ := (pointAction H P s f / P f - π W) / P δL with htt₀
  have ht : ‖tt₀ - π 0‖ < 1 := by
    rw [map_zero, sub_zero, htt₀, norm_div, div_lt_one (norm_pos_iff.2 hPδ), norm_map_of_isOverValuation hOv δL]
    have e : pointAction H P s f / P f - π W = (pointAction H P s f - P f * π W) / P f := by field_simp
    rw [e, norm_div, norm_map_of_isOverValuation hOv f, div_lt_iff₀ (norm_pos_iff.2 hfΩ)]
    calc ‖pointAction H P s f - P f * π W‖ < ε := hcl
      _ ≤ ‖(δL : Ω)‖ * ‖(f : Ω)‖ := by rw [hε, sq]; exact mul_le_mul_of_nonneg_left hδf hδpos.le
  have hroot : Polynomial.eval₂ π tt₀ Pol = 0 := by
    have h1 := congrArg (Polynomial.eval₂ π tt₀) hPol
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hval P hOv s hs0 tt₀] at h1
    have e : P f * π W + P f * P δL * tt₀ = pointAction H P s f := by rw [htt₀]; field_simp; ring
    rw [e, eval_map_pointAction, hGf, map_zero] at h1
    have hc : π (MvPolynomial.C (δV * δV)) ≠ 0 := by
      rw [hπ, evalPoint_C, MulMemClass.coe_mul, map_mul]; exact mul_ne_zero hPδ hPδ
    exact (mul_eq_zero.1 h1.symm).resolve_left hc
  rw [hgv π (EquivariantActions.LetterComposition.isAdmissible_evalPoint_of_isPointOverValuation hP hs) tt₀ hroot ht]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  rw [hπ, evalPoint_C, ← hπ, htt₀]
  change pointAction H P s f = P f * (π W + P δL * ((pointAction H P s f / P f - π W) / P δL))
  field_simp
  ring

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows

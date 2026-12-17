import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRingValuationEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable {K : IntermediateField k Ω} {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F)

variable (C) in
def generatorsInChartRing : Option C.CoordinateIndex → C.R := fun o => o.elim (boundaryProductInChartRing C) (coordInChartRing C)

theorem comp_aeval_generatorsInChartRing (φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F) :
    (φ : C.R →+* F).comp (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom =
    (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) fun o => φ (generatorsInChartRing C o)).toRingHom := by
  refine RingHom.ext fun p => ?_
  change φ (MvPolynomial.aeval (generatorsInChartRing C) p) = MvPolynomial.aeval (fun o => φ (generatorsInChartRing C o)) p
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem exists_monic_lift_polyOverChartRing (h : C.IsStandardEtalePresentation θ G) : ∃ H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X], H.Monic ∧
    H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h := by
  have hrange : insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)) = Set.range (generatorsInChartRing C) := by
    ext f; constructor
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    · rintro ⟨_ | i, rfl⟩
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨i, rfl⟩]
  have hl : polyOverChartRing h ∈ Polynomial.lifts (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn := polyOverChartRing_coeff_mem_adjoin h n
    rw [hrange, Algebra.adjoin_range_eq_range_aeval] at hn
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 hn
    exact ⟨q, hq⟩
  obtain ⟨H, hH, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (polyOverChartRing_monic h)
  exact ⟨H, hm, hH⟩

theorem polyOverChartRing_map_eq_map_aeval (h : C.IsStandardEtalePresentation θ G) {H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]}
    (hH : H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h)
    (φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F) : (polyOverChartRing h).map (φ : C.R →+* F) =
    H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) fun o => φ (generatorsInChartRing C o)).toRingHom := by
  rw [← hH, Polynomial.map_map, comp_aeval_generatorsInChartRing]

theorem map_aeval_eval_thetaInChartRing_eq_zero (h : C.IsStandardEtalePresentation θ G) {H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]}
    (hH : H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h)
    (φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F) :
    (H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) fun o => φ (generatorsInChartRing C o)).toRingHom).eval (φ (thetaInChartRing h)) = 0 := by
  rw [← polyOverChartRing_map_eq_map_aeval h hH]
  have := ringHom_eval_eq_eval_map (φ : C.R →+* F) (polyOverChartRing h) (thetaInChartRing h)
  rw [polyOverChartRing_eval_thetaInChartRing_eq_zero h, map_zero] at this; exact this.symm

theorem valuation_aeval_sub_lt_one (hP1 : ∀ f, v (P f) ≤ 1) (T : Option C.CoordinateIndex → F) (hT : ∀ o, v (T o - P (generatorsInChartRing C o)) < 1)
    (q : MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) :
    v (MvPolynomial.aeval T q) ≤ 1 ∧ v (MvPolynomial.aeval (fun o => P (generatorsInChartRing C o)) q) ≤ 1 ∧
      v (MvPolynomial.aeval T q - MvPolynomial.aeval (fun o => P (generatorsInChartRing C o)) q) < 1 := by
  have hk := valuation_algebraMap_le_one v P hP1
  refine valuation_sub_lt_of_mem_adjoin v (MvPolynomial.aeval T) (MvPolynomial.aeval (fun o => P (generatorsInChartRing C o))) hk 1 one_pos
    (Set.range MvPolynomial.X) ?_ q (by rw [MvPolynomial.adjoin_range_X]; trivial)
  rintro _ ⟨j, rfl⟩
  simp only [MvPolynomial.aeval_X]
  refine ⟨?_, hP1 _, hT j⟩
  have e : T j = P (generatorsInChartRing C j) + (T j - P (generatorsInChartRing C j)) := by ring
  rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) (hT j).le)

theorem exists_root_near_thetaInChartRing [IsAlgClosed F] (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1)
    {H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]} (hm : H.Monic)
    (hH : H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h)
    (T : Option C.CoordinateIndex → F) (hT : ∀ o, v (T o - P (generatorsInChartRing C o)) < 1) :
    ∃ Θ, (H.map (MvPolynomial.aeval T).toRingHom).eval Θ = 0 ∧ v (Θ - P (thetaInChartRing h)) < 1 := by
  set GT := H.map (MvPolynomial.aeval T).toRingHom with hGT
  have h1 := valuation_eval_map_sub_lt v H (MvPolynomial.aeval T).toRingHom
    (MvPolynomial.aeval (fun o => P (generatorsInChartRing C o))).toRingHom 1 one_pos
    (fun i => (valuation_aeval_sub_lt_one v P hP1 T hT (H.coeff i)).2.2) (hP1 (thetaInChartRing h))
  rw [map_aeval_eval_thetaInChartRing_eq_zero h hH P, sub_zero, ← hGT] at h1
  have hm' : GT.Monic := hm.map _
  rw [(IsAlgClosed.splits GT).eval_eq_prod_roots_of_monic hm', map_multiset_prod, Multiset.map_map] at h1
  by_contra Hc
  push Not at Hc
  refine absurd h1 (not_lt.2 (Multiset.one_le_prod_of_one_le fun x hx => ?_))
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  have hr' : GT.eval r = 0 := (mem_roots hm'.ne_zero).1 hr
  simp only [Function.comp_apply]
  rw [Valuation.map_sub_swap]
  exact Hc r hr'

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

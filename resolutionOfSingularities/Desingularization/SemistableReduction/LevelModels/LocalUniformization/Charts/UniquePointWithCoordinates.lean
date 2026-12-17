import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AdjoinThetaCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F)

theorem valuation_prod_sub_prod_lt {ι : Type} (s : Finset ι) (a b : ι → F) (h : ∀ i ∈ s, v (a i - b i) < v (b i)) :
    v ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) < v (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hj' := h j (Finset.mem_insert_self _ _)
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by ring
    have hva : v (∏ i ∈ s, a i) = v (∏ i ∈ s, b i) := by
      have e2 : ∏ i ∈ s, a i = ∏ i ∈ s, b i + ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by ring
      rw [e2, v.map_add_eq_of_lt_left hs]
    rw [e, map_mul v (b j)]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul, hva]; exact mul_lt_mul_of_pos_right hj' (zero_le.trans_lt hs)
    · rw [map_mul]; exact mul_lt_mul_of_pos_left hs (zero_le.trans_lt hj')

theorem valuation_div_sub_div_lt_one {a b πF : F} (hab : v (a - b) < v b) (hP : v (πF / b) ≤ 1) :
    v (πF / a - πF / b) < 1 := by
  have hvb : 0 < v b := zero_le.trans_lt hab
  have hb : b ≠ 0 := fun h0 => by rw [h0, map_zero] at hvb; exact lt_irrefl _ hvb
  have hva : v a = v b := by
    have e2 : a = b + (a - b) := by ring
    rw [e2, v.map_add_eq_of_lt_left hab]
  have ha : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hva; exact hb ((Valuation.zero_iff v).1 hva.symm)
  have e : πF / a - πF / b = (πF / b) * ((b - a) / a) := by field_simp
  rw [e, map_mul, map_div₀ v (b - a) a, Valuation.map_sub_swap, hva]
  calc _ ≤ 1 * (v (a - b) / v b) := mul_le_mul_of_nonneg_right hP zero_le
    _ < 1 := by rw [one_mul]; exact (div_lt_one hvb).2 hab

variable (C) in
theorem boundaryProductInChartRing_mul_prod_coord : boundaryProductInChartRing C * ∏ i, coordInChartRing C (Sum.inl i) =
    algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) C.R ⟨C.π, (Valuation.mem_integer_iff _ _).2 C.pi_lt.le⟩ := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, Subalgebra.coe_algebraMap]
  exact C.prod_eq

theorem map_boundaryProductInChartRing_mul_prod_coord (φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F) :
    φ (boundaryProductInChartRing C) * ∏ i, φ (coordInChartRing C (Sum.inl i)) = algebraMap k F C.π := by
  rw [← map_prod, ← map_mul, boundaryProductInChartRing_mul_prod_coord C, AlgHom.commutes]; rfl

theorem eq_of_map_generatorsInChartRing_eq (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1) (Q1 Q2 : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F)
    (h1t : ∀ o, Q1 (generatorsInChartRing C o) = Q2 (generatorsInChartRing C o)) (h1 : ∀ f, v (Q1 f - P f) < 1)
    (h2 : ∀ f, v (Q2 f - P f) < 1) : Q1 = Q2 := by
  have hQ1 : ∀ f, v (Q1 f) ≤ 1 := fun f => valuation_le_one_of_sub_le_one v P Q1 hP1 f (h1 f).le
  have hQ2 : ∀ f, v (Q2 f) ≤ 1 := fun f => valuation_le_one_of_sub_le_one v P Q2 hP1 f (h2 f).le
  obtain ⟨H, -, hH⟩ := exists_monic_lift_polyOverChartRing h
  have e1 : (fun o => Q1 (generatorsInChartRing C o)) = fun o => Q2 (generatorsInChartRing C o) := funext h1t
  have r1 := map_aeval_eval_thetaInChartRing_eq_zero h hH Q1
  have r2 := map_aeval_eval_thetaInChartRing_eq_zero h hH Q2
  rw [e1] at r1
  rw [← polyOverChartRing_map_eq_map_aeval h hH] at r1 r2
  have hab : v (Q1 (thetaInChartRing h) - Q2 (thetaInChartRing h)) < 1 := by
    have e : Q1 (thetaInChartRing h) - Q2 (thetaInChartRing h) = (Q1 (thetaInChartRing h) - P (thetaInChartRing h)) - (Q2 (thetaInChartRing h) - P (thetaInChartRing h)) := by
      ring
    rw [e]; exact lt_of_le_of_lt (v.map_sub _ _) (max_lt (h1 _) (h2 _))
  have hd : v ((derivative ((polyOverChartRing h).map (Q2 : C.R →+* F))).eval (Q2 (thetaInChartRing h))) = 1 := by
    rw [derivative_map]
    have e := ringHom_eval_eq_eval_map (Q2 : C.R →+* F) (derivative (polyOverChartRing h)) (thetaInChartRing h)
    have e' : ((derivative (polyOverChartRing h)).map (Q2 : C.R →+* F)).eval (Q2 (thetaInChartRing h)) =
        Q2 ((derivative (polyOverChartRing h)).eval (thetaInChartRing h)) := e.symm
    rw [e']; exact valuation_apply_eq_one_of_valuation_eq_one v Q2 hQ2 _ (valuation_derivative_polyOverChartRing_eval_eq_one h)
  have hq := valuation_eval_sub_eq v (p := (polyOverChartRing h).map (Q2 : C.R →+* F))
    (fun i => by rw [coeff_map]; exact hQ2 _) (hQ1 _) (hQ2 _) hd hab
  rw [r1, r2, sub_zero, map_zero, eq_comm, Valuation.zero_iff, sub_eq_zero] at hq
  have hadj : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)
      (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) ≤ AlgHom.equalizer Q1 Q2 :=
    Algebra.adjoin_le (by
      rintro _ (rfl | rfl | ⟨i, rfl⟩)
      · exact hq
      · exact h1t none
      · exact h1t (some i))
  ext f
  obtain ⟨g, h', hg, hh, hh1, e⟩ := exists_mul_eq_mem_adjoin_of_valuation_eq_one h f
  have eg : Q1 g = Q2 g := hadj hg
  have eh : Q1 h' = Q2 h' := hadj hh
  have hne : Q2 h' ≠ 0 := by
    have := valuation_eq_one_of_sub_lt_one v P Q2 hP1 h' hh1 (h2 h')
    intro h0; rw [h0, map_zero] at this; exact zero_ne_one this
  have : Q1 f * Q1 h' = Q2 f * Q2 h' := by rw [← map_mul, ← map_mul, e, eg]
  rw [eh] at this; exact mul_right_cancel₀ hne this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

theorem existsUniquePointWithCoordinates_of_chartHasStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hS : ChartHasStandardPresentation k Ω w) : ExistsUniquePointWithCoordinates k Ω w := by
  intro K C F _ _ _ v P hC T hT
  obtain ⟨hind, θ, G, h⟩ := hS K C
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hC f).1
  obtain ⟨H, hm, hH⟩ := exists_monic_lift_polyOverChartRing h
  have hnu : ∀ i, C.logScale i ∈ C.R := fun i => by
    rcases i with i | i
    · exact (C.x_mem i).1
    · exact one_mem _
  have hTt : ∀ i, v (T i - P (coordInChartRing C i)) < 1 := fun i =>
    (hT i (coordInChartRing C i) ⟨C.logScale i, hnu i⟩ rfl rfl).trans_le (hP1 _)
  have hTx : ∀ i, v (T (Sum.inl i) - P (coordInChartRing C (Sum.inl i))) < v (P (coordInChartRing C (Sum.inl i))) :=
    fun i => hT (Sum.inl i) (coordInChartRing C (Sum.inl i)) (coordInChartRing C (Sum.inl i)) rfl rfl
  have hπF : algebraMap k F C.π ≠ 0 := fun h0 => C.pi_ne ((map_eq_zero _).1 h0)
  have hrP := map_boundaryProductInChartRing_mul_prod_coord (C := C) P
  have hPne : ∏ i, P (coordInChartRing C (Sum.inl i)) ≠ 0 := fun h0 => hπF (by rw [← hrP, h0, mul_zero])
  have hPx0 : P (boundaryProductInChartRing C) = algebraMap k F C.π / ∏ i, P (coordInChartRing C (Sum.inl i)) := by
    rw [← hrP, mul_div_cancel_right₀ _ hPne]
  have hpr := valuation_prod_sub_prod_lt v Finset.univ (fun i => T (Sum.inl i)) (fun i => P (coordInChartRing C (Sum.inl i)))
    (fun i _ => hTx i)
  have hTne : ∏ i, T (Sum.inl i) ≠ 0 := fun h0 => by
    rw [h0, zero_sub, v.map_neg] at hpr; exact lt_irrefl _ hpr
  let T' : Option C.CoordinateIndex → F := fun o => o.elim (algebraMap k F C.π / ∏ i, T (Sum.inl i)) T
  have hT' : ∀ o, v (T' o - P (generatorsInChartRing C o)) < 1 := by
    rintro (_ | i)
    · change v (algebraMap k F C.π / ∏ i, T (Sum.inl i) - P (boundaryProductInChartRing C)) < 1
      rw [hPx0]
      exact valuation_div_sub_div_lt_one v hpr (by rw [← hPx0]; exact hP1 _)
    · exact hTt i
  have hx0' : T' none * ∏ i, T' (some (Sum.inl i)) = algebraMap k F C.π :=
    div_mul_cancel₀ _ hTne
  obtain ⟨Θ, hΘ, hΘP⟩ := exists_root_near_thetaInChartRing v P h hP1 hm hH T' hT'
  obtain ⟨Q, hQg, hQθ⟩ := exists_algHom_of_root v P T' Θ hind h hP1 hm hH hT' hx0' hΘ hΘP
  have hle : ∀ o, v (T' o) ≤ 1 := fun o => by
    have e : T' o = P (generatorsInChartRing C o) + (T' o - P (generatorsInChartRing C o)) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) (hT' o).le)
  have hQP : ∀ f, v (Q f - P f) < 1 := valuation_sub_lt_one_of_generators v P Q h hP1
    (fun i => by rw [show coordInChartRing C i = generatorsInChartRing C (some i) from rfl, hQg]; exact ⟨hle _, hT' _⟩)
    (by rw [show boundaryProductInChartRing C = generatorsInChartRing C none from rfl, hQg]; exact ⟨hle _, hT' _⟩)
    (by rw [hQθ]; refine ⟨?_, hΘP⟩
        have e : Θ = P (thetaInChartRing h) + (Θ - P (thetaInChartRing h)) := by ring
        rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) hΘP.le))
  refine ⟨Q, ⟨fun i f hf => ?_, hQP⟩, ?_⟩
  · rw [show f = coordInChartRing C i from Subtype.ext hf]; exact hQg (some i)
  · rintro Q' ⟨hQ't, hQ'P⟩
    refine eq_of_map_generatorsInChartRing_eq v P h hP1 Q' Q (fun o => ?_) hQ'P hQP
    have hxx : ∀ i, Q' (coordInChartRing C (Sum.inl i)) = Q (coordInChartRing C (Sum.inl i)) := fun i => by
      rw [hQ't (Sum.inl i) _ rfl]; exact (hQg (some (Sum.inl i))).symm
    rcases o with _ | i
    · have r1 := map_boundaryProductInChartRing_mul_prod_coord (C := C) Q'
      have r2 := map_boundaryProductInChartRing_mul_prod_coord (C := C) Q
      have hne : ∏ i, Q (coordInChartRing C (Sum.inl i)) ≠ 0 := fun h0 => hπF (by rw [← r2, h0, mul_zero])
      rw [Finset.prod_congr rfl (fun i _ => hxx i)] at r1
      exact mul_right_cancel₀ hne (r1.trans r2.symm)
    · change Q' (coordInChartRing C i) = Q (coordInChartRing C i)
      rw [hQ't i _ rfl]; exact (hQg (some i)).symm

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

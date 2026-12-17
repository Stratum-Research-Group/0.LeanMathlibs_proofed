import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CloseSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : ValuationChart w K)

theorem ringHom_eval_eq_eval_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : A[X]) (x : A) :
    φ (p.eval x) = (p.map φ).eval (φ x) := by
  rw [eval_map, eval, hom_eval₂, RingHom.comp_id]

def coordInChartRing : C.CoordinateIndex → C.R := fun i => ⟨C.coord i, C.coord_mem i⟩

def boundaryProductInChartRing : C.R := ⟨C.x0, C.x0_mem.1⟩

theorem baseAlgebra_le_ring : C.baseAlgebra ≤ C.R :=
  Algebra.adjoin_le (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact C.x0_mem.1
    · exact C.coord_mem i)

variable {C} {θ : Ω} {G : Polynomial Ω}

theorem theta_mem_ring (h : C.IsStandardEtalePresentation θ G) : θ ∈ C.R := by
  rw [h.2.2.2.2.2]; exact le_centerSubalgebra _ (le_sup_right (a := C.baseAlgebra) (Algebra.subset_adjoin rfl))

def thetaInChartRing (h : C.IsStandardEtalePresentation θ G) : C.R := ⟨θ, theta_mem_ring h⟩

noncomputable def polyOverChartRing (h : C.IsStandardEtalePresentation θ G) : C.R[X] :=
  ∑ i ∈ G.support, monomial i (⟨G.coeff i, baseAlgebra_le_ring C (h.2.1 i)⟩ : C.R)

theorem coeff_polyOverChartRing (h : C.IsStandardEtalePresentation θ G) (n : ℕ) : (((polyOverChartRing h).coeff n : C.R) : Ω) = G.coeff n := by
  classical
  rw [polyOverChartRing, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_monomial_apply, if_pos rfl]
  · intro b _ hb; rw [Polynomial.coeff_monomial_apply, if_neg hb]
  · intro hn; rw [Polynomial.coeff_monomial_apply, if_pos rfl]; exact Subtype.ext (by simpa using hn)

variable (C) in
theorem mem_adjoin_of_val_mem_adjoin_image {S : Set C.R} {f : C.R}
    (hf : (f : Ω) ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (C.R.val '' S)) : f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) S := by
  rw [Algebra.adjoin_image] at hf
  obtain ⟨g, hg, hgf⟩ := hf
  rwa [← Subtype.ext hgf]

variable (C) in
theorem baseAlgebra_sup_adjoin_eq (θ : Ω) : C.baseAlgebra ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ} =
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) := by
  rw [Set.insert_eq θ, Algebra.adjoin_union, sup_comm]; rfl

theorem polyOverChartRing_map_val (h : C.IsStandardEtalePresentation θ G) : (polyOverChartRing h).map C.R.val.toRingHom = G := by
  ext n; rw [coeff_map]; exact coeff_polyOverChartRing h n

theorem polyOverChartRing_coeff_mem_adjoin (h : C.IsStandardEtalePresentation θ G) (i : ℕ) :
    (polyOverChartRing h).coeff i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C))) := by
  have e : insert C.x0 (Set.range C.coord) = C.R.val '' (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C))) := by
    rw [Set.image_insert_eq, ← Set.range_comp]; rfl
  have hf : (((polyOverChartRing h).coeff i : C.R) : Ω) ∈ C.baseAlgebra := by rw [coeff_polyOverChartRing]; exact h.2.1 i
  rw [ValuationChart.baseAlgebra, e] at hf
  exact mem_adjoin_of_val_mem_adjoin_image C hf

theorem polyOverChartRing_monic (h : C.IsStandardEtalePresentation θ G) : (polyOverChartRing h).Monic := by
  exact Polynomial.monic_of_injective (f := C.R.val.toRingHom) Subtype.val_injective (by rw [polyOverChartRing_map_val h]; exact h.1)

theorem polyOverChartRing_eval_thetaInChartRing_eq_zero (h : C.IsStandardEtalePresentation θ G) : (polyOverChartRing h).eval (thetaInChartRing h) = 0 := by
  refine Subtype.ext (?_ : (((polyOverChartRing h).eval (thetaInChartRing h) : C.R) : Ω) = 0)
  have e1 := ringHom_eval_eq_eval_map C.R.val.toRingHom (polyOverChartRing h) (thetaInChartRing h)
  rw [polyOverChartRing_map_val h] at e1
  exact e1.trans h.2.2.2.1

theorem valuation_derivative_polyOverChartRing_eval_eq_one (h : C.IsStandardEtalePresentation θ G) : w (((derivative (polyOverChartRing h)).eval (thetaInChartRing h) : C.R) : Ω) = 1 := by
  have e1 := ringHom_eval_eq_eval_map C.R.val.toRingHom (derivative (polyOverChartRing h)) (thetaInChartRing h)
  rw [← derivative_map, polyOverChartRing_map_val h] at e1
  exact (congrArg w e1).trans h.2.2.2.2.1

theorem mem_adjoin_chartRing_of_val_mem_adjoin (h : C.IsStandardEtalePresentation θ G) {f : C.R}
    (hf : (f : Ω) ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) :
    f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) := by
  have e : insert θ (insert C.x0 (Set.range C.coord)) = C.R.val '' (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]; rfl
  rw [e] at hf
  exact mem_adjoin_of_val_mem_adjoin_image C hf

theorem exists_mul_eq_mem_adjoin_of_valuation_eq_one (h : C.IsStandardEtalePresentation θ G) (f : C.R) : ∃ g h' : C.R,
    g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) ∧
    h' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) ∧
    w (h' : Ω) = 1 ∧ f * h' = g := by
  have hf : (f : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) := by
    rw [← baseAlgebra_sup_adjoin_eq C θ, ← h.2.2.2.2.2]; exact f.2
  obtain ⟨g, hg, h', hh, h1, e⟩ := mem_centerSubalgebra.1 hf
  have hgR : g ∈ C.R := by rw [h.2.2.2.2.2, baseAlgebra_sup_adjoin_eq C θ]; exact le_centerSubalgebra _ hg
  have hhR : h' ∈ C.R := by rw [h.2.2.2.2.2, baseAlgebra_sup_adjoin_eq C θ]; exact le_centerSubalgebra _ hh
  refine ⟨⟨g, hgR⟩, ⟨h', hhR⟩, mem_adjoin_chartRing_of_val_mem_adjoin h hg, mem_adjoin_chartRing_of_val_mem_adjoin h hh, h1, Subtype.ext ?_⟩
  have h0 : h' ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  change (f : Ω) * h' = g
  rw [e, div_mul_cancel₀ _ h0]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RootUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExpNegEpsProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

theorem ne_zero_of_isMonomial (C' : ValuationChart (ValuationAtlases.normValuation Ω) K) {b : Ω} (h : C'.IsMonomial b) : b ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he, a, rfl⟩ := h
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hγ) he0)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C'.valIndep.1 i))

theorem algHom_complementCoord_eq_pi_div_prod (C' : ValuationChart (ValuationAtlases.normValuation Ω) K) (Q : K →ₐ[k] Ω) :
    Q ⟨C'.x0, mem_field_of_mem_ring C' C'.x0_mem.1⟩ =
      algebraMap k Ω C'.π / ∏ i, Q ⟨C'.coord (Sum.inl i), mem_field_of_mem_ring C' (coord_mem_ring C' (Sum.inl i))⟩ := by
  have e : (⟨C'.x0, mem_field_of_mem_ring C' C'.x0_mem.1⟩ : K) * ∏ i, (⟨C'.coord (Sum.inl i), mem_field_of_mem_ring C' (coord_mem_ring C' (Sum.inl i))⟩ : K) =
      algebraMap k K C'.π := Subtype.ext (by push_cast; exact C'.prod_eq)
  have h := congrArg Q e
  rw [map_mul, map_prod, AlgHom.commutes] at h
  rw [← h, mul_div_cancel_right₀]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero Q).2 fun h0 =>
    C'.valIndep.1 i (congrArg Subtype.val h0)

theorem algHom_apply_eq_of_coord_eq (C' : ValuationChart (ValuationAtlases.normValuation Ω) K) {ϑ : Ω} {G' : Polynomial Ω}
    (hstd' : C'.IsStandardEtalePresentation ϑ G') (Q₁ Q₂ : K →ₐ[k] Ω)
    (ht : ∀ i, Q₁ ⟨C'.coord i, mem_field_of_mem_ring C' (coord_mem_ring C' i)⟩ = Q₂ ⟨C'.coord i, mem_field_of_mem_ring C' (coord_mem_ring C' i)⟩)
    (hϑ : Q₁ ⟨ϑ, mem_field_of_mem_ring C' (mem_ring_of_isStandardEtalePresentation hstd')⟩ = Q₂ ⟨ϑ, mem_field_of_mem_ring C' (mem_ring_of_isStandardEtalePresentation hstd')⟩)
    {f : Ω} (hf : f ∈ C'.R) : Q₁ ⟨f, mem_field_of_mem_ring C' hf⟩ = Q₂ ⟨f, mem_field_of_mem_ring C' hf⟩ := by
  have hx0 : Q₁ ⟨C'.x0, mem_field_of_mem_ring C' C'.x0_mem.1⟩ = Q₂ ⟨C'.x0, mem_field_of_mem_ring C' C'.x0_mem.1⟩ := by
    rw [algHom_complementCoord_eq_pi_div_prod C' Q₁, algHom_complementCoord_eq_pi_div_prod C' Q₂, Finset.prod_congr rfl fun i _ => ht (Sum.inl i)]
  have hadj : ∀ x (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (insert ϑ (insert C'.x0 (Set.range C'.coord)))),
      Q₁ ⟨x, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hx)⟩ = Q₂ ⟨x, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hx)⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | ⟨i, rfl⟩
      · exact hϑ
      · exact hx0
      · exact ht i
    | algebraMap c =>
      have e : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' (Subalgebra.algebraMap_mem _ c))⟩ : K) =
        algebraMap k K c := rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' (add_mem hx hy))⟩ : K) =
        ⟨x, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hx)⟩ + ⟨y, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hy)⟩ := rfl
      rw [e, map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' (mul_mem hx hy))⟩ : K) =
        ⟨x, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hx)⟩ * ⟨y, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hy)⟩ := rfl
      rw [e, map_mul, map_mul, ihx, ihy]
  have hf' := hf
  rw [hstd'.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq C' ϑ] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have e : (⟨g / h, mem_field_of_mem_ring C' hf⟩ : K) =
      ⟨g, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hg)⟩ / ⟨h, mem_field_of_mem_ring C' (adjoin_coord_complementCoord_le_ring hstd' hh)⟩ := rfl
  rw [e, map_div₀, map_div₀, hadj g hg, hadj h hh]

variable {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial Ω}

theorem eventually_norm_shiftedPoint_sub_le_mul_norm (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPointOneVar K u r)
    {θ₀ θ' : ℝ} (hθ : θ₀ < θ') (n : C.R) (hn : ‖shiftedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖) :
    ∀ᶠ s in 𝓝 r, ∀ b : Ω, ‖b‖ ≤ s → ‖shiftedPoint C hS j b n - n‖ ≤ θ' * ‖(n : Ω)‖ := by
  by_cases h0 : (n : Ω) = 0
  · have : n = 0 := Subtype.ext h0
    exact Eventually.of_forall fun s b _ => by rw [this]; simp
  have hnp : 0 < ‖(n : Ω)‖ := norm_pos_iff.2 h0
  exact eventually_norm_shiftedPoint_sub_le_of_lt hS hstd hr0 hr hu n (hn.trans_lt (mul_lt_mul_of_pos_right hθ hnp))

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

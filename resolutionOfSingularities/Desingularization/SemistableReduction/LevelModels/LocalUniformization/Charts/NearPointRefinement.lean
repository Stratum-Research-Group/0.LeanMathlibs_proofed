import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isRefinedBy_isMonomial_of_mem (hE : HasMonomialLocalUniformization w K) (C : ValuationChart w K) {g h' : Ω} (hg : g ∈ C.R) (hh : h' ∈ C.R)
    (hg0 : g ≠ 0) (hh0 : h' ≠ 0) : ∃ C' : ValuationChart w K, C.IsRefinedBy C' ∧ C'.IsMonomial g ∧ C'.IsMonomial h' := by
  classical
  obtain ⟨B, hB, hRB⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨C', hC'B, hC'S⟩ := hE B hB (insert g (insert h' (Finset.univ.image C.x))) (by
    intro ψ hψ
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨C.mem_field_of_mem_ring hg, hg0⟩
    · exact ⟨C.mem_field_of_mem_ring hh, hh0⟩
    · exact ⟨C.mem_field_of_mem_ring (C.x_mem i).1, C.boundaryCoord_ne_zero i⟩)
  have hle : C.R ≤ C'.R := by rw [hRB, ← C'.centerSubalgebra_ring]; exact centerSubalgebra_mono hC'B.1
  refine ⟨C', ⟨hC'B.mono (by rw [hRB]; exact le_centerSubalgebra B) hle, fun i => (hC'S _ (by simp)).1⟩,
    (hC'S g (by simp)).1, (hC'S h' (by simp)).1⟩

variable {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0)

def onChartRing (P : K →ₐ[k] F) (C : ValuationChart w K) : C.R →ₐ[groundValuationRing k w] F where
  toFun f := P ⟨f, C.mem_field_of_mem_ring f.2⟩
  map_one' := P.map_one
  map_mul' f g := P.map_mul ⟨f, C.mem_field_of_mem_ring f.2⟩ ⟨g, C.mem_field_of_mem_ring g.2⟩
  map_zero' := P.map_zero
  map_add' f g := P.map_add ⟨f, C.mem_field_of_mem_ring f.2⟩ ⟨g, C.mem_field_of_mem_ring g.2⟩
  commutes' c := P.commutes (c : k)

theorem onChartRing_apply (P : K →ₐ[k] F) (C : ValuationChart w K) (f : C.R) : onChartRing P C f = P ⟨f, C.mem_field_of_mem_ring f.2⟩ := rfl

theorem exists_valuation_sub_le_of_isNear_of_isRefinedBy (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PointLiftingAlongRefinement k Ω w) (hL : NearPointsLipschitz k Ω w) (hJ : LogJacobianExistsAndMultiplicative k Ω w)
    (C C' : ValuationChart w K) (hLE : C.IsRefinedBy C') (P : K →ₐ[k] F)
    (P₀ Q : C.R →ₐ[groundValuationRing k w] F) (δ : ℝ≥0) (hPw : ∀ f : K, v (P f) = w f)
    (hP₀ : ∀ (f : C.R) (g : K), (f : Ω) = g → P₀ f = P g)
    (hN : IsNear v C P₀ Q δ) (hδ : δ < C.expNegEps ^ 2) :
    ∃ J : Ω, C.expNegEps ≤ w J ∧ w J ≤ 1 ∧ 0 < w J ∧ ∀ g : C.R, C'.IsMonomial g →
      v (Q g - P₀ g) ≤ δ / w J * v (P₀ g) := by
  have hle : C.R ≤ C'.R := hLE.1.1
  obtain ⟨⟨J, hJL⟩, hJall⟩ := hJ K C C' hLE
  obtain ⟨-, hJR, -⟩ := hJall J hJL
  have hJe : C.expNegEps ≤ w J := csInf_le (OrderBot.bddBelow _) ⟨C', J, hLE, hJL, rfl⟩
  have he0 : 0 < C.expNegEps := by
    rcases eq_or_lt_of_le (zero_le (a := C.expNegEps)) with h0 | h0
    · rw [← h0] at hδ; simp at hδ
    · exact h0
  have hJ0 : 0 < w J := lt_of_lt_of_le he0 hJe
  have hJ1 : w J ≤ 1 := C'.valuation_le_one hJR
  let P' : C'.R →ₐ[groundValuationRing k w] F := onChartRing P C'
  have hP'w : ∀ f : C'.R, v (P' f) = w f := fun f => hPw _
  have hP'0 : ∀ f : C.R, P' ⟨f, hle f.2⟩ = P₀ f := fun f => (hP₀ f _ rfl).symm
  have hcent : ∀ f : C'.R, v (P' f) ≤ 1 ∧ (w f < 1 → v (P' f) < 1) := fun f => by
    rw [hP'w]; exact ⟨C'.valuation_le_one f.2, id⟩
  have hδJ2 : δ < w J ^ 2 := lt_of_lt_of_le hδ (pow_le_pow_left₀ (zero_le (a := _)) hJe 2)
  have hδJ : δ < v (P' ⟨J, hJR⟩) ^ 2 := by rw [hP'w]; exact hδJ2
  obtain ⟨Q', hQ'e, hQ'n, hQ'b⟩ := hB K C C' hle hLE ⟨J, hJR⟩ hJL F v P' Q δ hcent
    (fun i f hf h0 => by
      have := hP'w f
      rw [h0, map_zero, hf, eq_comm, Valuation.zero_iff] at this
      exact C'.boundaryCoord_ne_zero i this)
    (fun f => by rw [hP'0]; exact hN.1 f) (fun i f n hf hn => by rw [hP'0, hP'0]; exact hN.2 i f n hf hn) hδJ
  have hδ' : δ / w J < 1 := by
    rw [div_lt_one₀ hJ0]
    refine lt_of_lt_of_le hδJ2 ?_
    calc w J ^ 2 ≤ w J ^ 1 := pow_le_pow_of_le_one (zero_le (a := _)) hJ1 (by norm_num)
      _ = w J := pow_one _
  have hN' : IsNear v C' P' Q' (δ / w J) := ⟨hQ'n, fun i f n hf hn => by
    have := hQ'b i f n hf hn
    rw [hP'w ⟨J, hJR⟩] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]; exact this⟩
  have hlip := (hL K C' F v P' Q' (δ / w J) hcent hN' hδ').2
  refine ⟨J, hJe, hJ1, hJ0, fun g hg => ?_⟩
  have := hlip ⟨g, hle g.2⟩ hg
  rw [hQ'e g, hP'0] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

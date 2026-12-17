import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.IntegralValuationBounds
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem exists_fg_subalgebra_root_minpoly_of_valuation_eq_one (hw : IsAdmissibleBase k Ω w) (F : IntermediateField k Ω) (θ : Ω) (hθ : θ ∈ henselization w F)
    (h1 : w θ = 1)
    (hr : ∀ r ∈ ((minpoly F θ).map (algebraMap F Ω)).roots, r ≠ θ → w r < 1) :
    ∃ (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ : Ω), A.FG ∧ (A : Set Ω) ⊆ F ∧
      (∀ f ∈ A, w f ≤ 1) ∧ IsHenselRoot w A G θ₀ θ ∧ G = (minpoly F θ).map (algebraMap F Ω) := by
  classical
  have hsep : IsSeparable F θ := hθ.1
  have hint : IsIntegral F θ := hsep.isIntegral
  set G := (minpoly F θ).map (algebraMap F Ω) with hGdef
  have hmon : G.Monic := (minpoly.monic hint).map _
  have hspl : G.Splits := IsAlgClosed.splits G
  have hGθ : G.eval θ = 0 := by rw [hGdef, eval_map, ← aeval_def, minpoly.aeval]
  have hθr : θ ∈ G.roots := (mem_roots hmon.ne_zero).2 hGθ
  have hnd : G.roots.Nodup := nodup_roots (Polynomial.Separable.map hsep)
  have hle : ∀ r ∈ G.roots, w r ≤ 1 := by
    intro r hr'
    by_cases h : r = θ
    · rw [h, h1]
    · exact (hr r hr' h).le
  have hcoef : ∀ i, w (G.coeff i) ≤ 1 := by
    intro i
    rw [hspl.eq_prod_roots_of_monic hmon]
    exact valuation_coeff_prod_X_sub_C_le_one _ hle i
  have hder : w ((derivative G).eval θ) = 1 := by
    rw [hspl.eval_root_derivative hmon hθr, map_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.1 ha
    rw [hnd.mem_erase_iff] at ha'
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hr a ha'.2 ha'.1), h1]
  obtain ⟨c, hcF, hc⟩ := hθ.2 1 one_pos
  have hc1 : w c ≤ 1 := by
    have : c = θ - (θ - c) := by ring
    rw [this]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1.le hc.le)
  refine ⟨Algebra.adjoin (groundValuationRing k w) (↑(insert c G.coeffs) : Set Ω), G, c, ⟨_, rfl⟩, ?_, ?_, ?_, rfl⟩
  · refine Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.GroundValuationRing.adjoin_groundValuationRing_subset_intermediateField F ?_
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hcF
    · obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.1 hx
      rw [hGdef, coeff_map]
      exact (minpoly F θ |>.coeff n).2
  · apply valuation_le_one_of_mem_adjoin hw
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hc1
    · obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.1 hx
      exact hcoef n
  · refine ⟨hmon, fun i => ?_, Algebra.subset_adjoin (by simp), hGθ, hder, hc⟩
    by_cases h0 : G.coeff i = 0
    · rw [h0]
      exact zero_mem _
    · exact Algebra.subset_adjoin (by simp [coeff_mem_coeffs h0])

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftedPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

noncomputable def newtonIterate (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (j : Fin C.c) (hstd : C.IsStandardEtalePresentation θ G) :
    ℕ → Ω → Ω
  | 0 => fun _ => θ
  | n + 1 => fun b => newtonIterate hS j hstd n b - ((derivative G).eval θ)⁻¹ * (shiftedPoly hS j hstd b).eval (newtonIterate hS j hstd n b)

variable {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)}

theorem norm_newtonIterate_sub_le (hstd : C.IsStandardEtalePresentation θ G) {b : Ω} (hb : ‖b‖ < 1)
    (n : ℕ) : ‖newtonIterate hS j hstd n b - θ‖ ≤ ‖b‖ ∧
      ‖newtonIterate hS j hstd n b - shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩‖ ≤ ‖b‖ ^ (n + 1) := by
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_mem_ring C (mem_ring_of_isStandardEtalePresentation hstd)
  have hz := shiftedPoly_eval_shiftedPoint_eq_zero (hS := hS) (j := j) hstd b
  have hzθ : ‖shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩ - θ‖ < 1 := norm_shiftedPoint_sub_lt_one hb _
  have hc := shiftedPoly_coeffsClose (hS := hS) (j := j) hstd hb
  have hg := norm_shiftedPoly_coeff_le_one (hS := hS) (j := j) hstd hb
  have hzb := norm_root_sub_le_of_coeffsClose hg hc (norm_nonneg _) hb hθ hstd.2.2.2.1 (norm_eval_derivative_eq_one hstd) hz hzθ
  induction n with
  | zero => exact ⟨by simp [newtonIterate], by show ‖θ - _‖ ≤ _; rw [zero_add, pow_one, norm_sub_rev]; exact hzb⟩
  | succ n ih =>
    have h2 : ‖newtonIterate hS j hstd (n + 1) b - shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩‖ ≤ ‖b‖ ^ (n + 2) := by
      refine (norm_newton_step_sub_root_le hg hc (norm_nonneg _) hb hθ hstd.2.2.2.1 (norm_eval_derivative_eq_one hstd) hz hzθ ih.1).trans ?_
      rw [pow_succ' ‖b‖ (n + 1)]
      exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)
    refine ⟨(norm_sub_le_max_norm_sub _ (shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩) _).trans (max_le ?_ hzb), h2⟩
    exact h2.trans (pow_le_of_le_one (norm_nonneg _) hb.le (by omega))

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω] {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)}

theorem isUniformLimitOfPolynomials_newtonIterate (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (hstd : C.IsStandardEtalePresentation θ G) {s₀ : ℝ}
    (hs : s₀ < 1) (n : ℕ) : IsUniformLimitOfPolynomials C.R s₀ (newtonIterate hS j hstd n) := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_ring C hf
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_mem_ring C (mem_ring_of_isStandardEtalePresentation hstd)
  have hb1 : ∀ n b, ‖b‖ ≤ s₀ → ‖newtonIterate hS j hstd n b‖ ≤ 1 := fun n b hb =>
    norm_le_one_of_norm_sub_le_one hθ ((norm_newtonIterate_sub_le (hS := hS) hstd (hb.trans_lt hs) n).1.trans (hb.trans hs.le))
  induction n with
  | zero => exact approx_const (mem_ring_of_isStandardEtalePresentation hstd)
  | succ n ih =>
    have e : newtonIterate hS j hstd (n + 1) = fun b => newtonIterate hS j hstd n b - ((derivative G).eval θ)⁻¹ *
        ∑ i ∈ Finset.range ((ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd).natDegree + 1),
          shiftedPoint C hS j b ⟨G.coeff i, coeff_mem_ring_of_isStandardEtalePresentation hstd i⟩ * newtonIterate hS j hstd n b ^ i := by
      funext b
      change newtonIterate hS j hstd n b - _ * (shiftedPoly hS j hstd b).eval (newtonIterate hS j hstd n b) = _
      rw [eval_eq_sum_range' (n := (ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd).natDegree + 1)
        (Nat.lt_succ_of_le (natDegree_map_le))]
      simp only [shiftedPoly_coeff]
    rw [e]
    refine isUniformLimitOfPolynomials_sub ih (isUniformLimitOfPolynomials_mul hR hs.le (approx_const (inv_eval_derivative_mem_ring hstd)) (isUniformLimitOfPolynomials_sum hR _ fun i _ =>
      isUniformLimitOfPolynomials_mul hR hs.le (isUniformLimitOfPolynomials_shiftedPoint_of_mem_baseAlgebra hs (hstd.2.1 i)) (isUniformLimitOfPolynomials_pow hR hs.le ih (hb1 n) i)
        fun b hb => norm_shiftedPoint_le_one (hb.trans_lt hs) _) fun _ _ => norm_le_one_of_mem_ring C (inv_eval_derivative_mem_ring hstd))

theorem isUniformLimitOfPolynomials_shiftedPoint_generator (hstd : C.IsStandardEtalePresentation θ G) {s₀ : ℝ}
    (hs0 : 0 ≤ s₀) (hs : s₀ < 1) : IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩ := by
  refine isUniformLimitOfPolynomials_of_uniform_approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hs
  refine ⟨newtonIterate hS j hstd n, isUniformLimitOfPolynomials_newtonIterate hS hstd hs n, fun b hb => ?_⟩
  rw [norm_sub_rev]
  refine (norm_newtonIterate_sub_le (hS := hS) hstd (hb.trans_lt hs) n).2.trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
  exact (pow_le_pow_of_le_one hs0 hs.le (Nat.le_succ n)).trans hn.le

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

theorem isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin_coords (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < 1) {x : Ω}
    (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (insert θ (insert C.x0 (Set.range C.coord)))) :
    IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨x, adjoin_coord_complementCoord_le_ring hstd hx⟩ :=
  (isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin (hS := hS) (j := j) hs (by
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨_, isUniformLimitOfPolynomials_shiftedPoint_generator hstd hs0 hs⟩
    · exact ⟨_, isUniformLimitOfPolynomials_shiftedPoint_complementCoord hs⟩
    · exact ⟨_, isUniformLimitOfPolynomials_shiftedPoint_coord hs i⟩) hx).2

theorem isUniformLimitOfPolynomials_shiftedPoint (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < 1) (f : C.R) :
    IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b f := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_ring C hf
  obtain ⟨f, hf⟩ := f
  have hf' := hf
  rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq C θ] at hf'
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgR := adjoin_coord_complementCoord_le_ring hstd hg
  have hhR := adjoin_coord_complementCoord_le_ring hstd hh
  have hhi : h⁻¹ ∈ C.R := by
    rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq C θ]; exact ⟨1, Subalgebra.one_mem _, h, hh, hh1, by rw [one_div]⟩
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1'
  have Ah := isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin_coords (j := j) hS hstd hs0 hs hh
  obtain ⟨p, hp, hp'⟩ := Ah (1 / 2) (by norm_num)
  have hc : ∀ b, ‖b‖ ≤ s₀ → ‖shiftedPoint C hS j b ⟨h, hhR⟩ - h‖ ≤ max (1 / 2) s₀ := fun b hb => by
    have h0 := hp' 0 (by simpa using hs0)
    simp only [shiftedPoint_zero] at h0
    change ‖h - p.eval 0‖ ≤ 1 / 2 at h0
    refine (norm_sub_le_max_norm_sub _ (p.eval b) _).trans (max_le ((hp' b hb).trans (le_max_left _ _)) ?_)
    refine (norm_sub_le_max_norm_sub _ (p.eval 0) _).trans (max_le ?_ ?_)
    · exact (norm_eval_sub_eval_le_of_coeffsMem hR hp (hb.trans hs.le) (by simp)).trans (by simpa using le_max_of_le_right hb)
    · rw [norm_sub_rev]; exact h0.trans (le_max_left _ _)
  have Ainv := isUniformLimitOfPolynomials_inv hR hs.le Ah hhi hh1' (le_max_of_le_right hs0) (max_lt (by norm_num) hs) hc
  have Ag := isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin_coords (j := j) hS hstd hs0 hs hg
  refine approx_congr (isUniformLimitOfPolynomials_mul hR hs.le Ag Ainv fun b hb => norm_shiftedPoint_le_one (hb.trans_lt hs) _) fun b _ => ?_
  have e1 : (⟨g / h, hf⟩ : C.R) = ⟨g, hgR⟩ * ⟨h⁻¹, hhi⟩ := Subtype.ext (div_eq_mul_inv g h)
  have e2 : shiftedPoint C hS j b ⟨h⁻¹, hhi⟩ = (shiftedPoint C hS j b ⟨h, hhR⟩)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have : (⟨h⁻¹, hhi⟩ : C.R) * ⟨h, hhR⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hh0)
    rw [this, map_one]
  rw [e1, map_mul, e2]

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

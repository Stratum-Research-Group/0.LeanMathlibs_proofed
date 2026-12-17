import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftedPointGaussBound
open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem mul_pow_le_of_forall_lt {c T r : ℝ} (i : ℕ) (hr0 : 0 < r)
    (h : ∀ s, 0 < s → s < r → c * s ^ i ≤ T) : c * r ^ i ≤ T := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ s in 𝓝 r, T < c * s ^ i :=
    ((continuous_const.mul (continuous_pow i)).tendsto r).eventually_const_lt hlt
  obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hr0)).exists
  exact absurd (h s hs2.1 hs2.2) (not_le.2 hs1)

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

theorem norm_shiftedPoint_sub_le_of_forall_lt_radius (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {r : ℝ} (hr0 : 0 < r) (hr : r < 1)
    (hgauss : ∀ s, 0 < s → s < r → ∃ u, IsGaussPointOneVar K u s) (f : C.R) {M : ℝ} (hM : 0 ≤ M)
    (hgood : ∀ s, 0 < s → s < r → ∀ b : Ω, ‖b‖ ≤ s → ‖shiftedPoint C hS j b f - f‖ ≤ M)
    {b : Ω} (hb : ‖b‖ ≤ r) : ‖shiftedPoint C hS j b f - f‖ ≤ M := by
  refine le_of_forall_pos_le_max hM fun ε hε => ?_
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_shiftedPoint (j := j) hS hstd hr0.le hr f ε hε
  have hq := coeffsMem_sub_C hp f.2
  have hcoef : ∀ i, ‖(p - Polynomial.C (f : Ω)).coeff i‖ * r ^ i ≤ max ε M := fun i =>
    mul_pow_le_of_forall_lt i hr0 fun s hs0 hsr => by
      obtain ⟨u, hu⟩ := hgauss s hs0 hsr
      refine (hu.2 _ (coeff_mem_field_of_coeffsMem hq) i).trans ?_
      simp only [eval_sub, eval_C]
      refine (norm_sub_le_max_norm_sub _ (shiftedPoint C hS j u f) _).trans (max_le ?_ ?_)
      · rw [norm_sub_rev]; exact le_max_of_le_left (hp' u (hu.1.le.trans hsr.le))
      · exact le_max_of_le_right (hgood s hs0 hsr u hu.1.le)
  have h1 := norm_eval_le_of_coeff_mul_pow_le hr0.le (le_max_of_le_right hM) hcoef hb
  simp only [eval_sub, eval_C] at h1
  exact (norm_sub_le_max_norm_sub _ (p.eval b) _).trans (max_le (le_max_of_le_left (hp' b hb)) h1)

theorem eventually_norm_shiftedPoint_sub_le_of_lt (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPointOneVar K u r)
    (f : C.R) {T : ℝ} (hT : ‖shiftedPoint C hS j u f - f‖ < T) :
    ∀ᶠ s in 𝓝 r, ∀ b : Ω, ‖b‖ ≤ s → ‖shiftedPoint C hS j b f - f‖ ≤ T := by
  set s₁ := (r + 1) / 2 with hs₁
  have hr1 : r < s₁ := by linarith
  have hs1 : s₁ < 1 := by linarith
  set ε := (‖shiftedPoint C hS j u f - f‖ + T) / 2 with hε
  have hεT : ε < T := by linarith
  have hε0 : 0 < ε := by have := norm_nonneg (shiftedPoint C hS j u f - f); linarith
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_shiftedPoint (j := j) hS hstd (hr0.trans hr1.le) hs1 f ε hε0
  have hq := coeffsMem_sub_C hp f.2
  set q := p - Polynomial.C (f : Ω)
  have hqu : ‖q.eval u‖ ≤ ε := by
    simp only [q, eval_sub, eval_C]
    refine (norm_sub_le_max_norm_sub _ (shiftedPoint C hS j u f) _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]; exact hp' u (hu.1.le.trans hr1.le)
    · linarith
  have hev : ∀ᶠ s in 𝓝 r, ∀ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * s ^ i < T := by
    rw [eventually_all_finset]
    intro i _
    exact ((continuous_const.mul (continuous_pow i)).tendsto r).eventually_lt_const
      (((hu.2 q (coeff_mem_field_of_coeffsMem hq) i).trans hqu).trans_lt hεT)
  have hlt : ∀ᶠ s in 𝓝 r, s < s₁ := eventually_lt_nhds hr1
  filter_upwards [hev, hlt] with s hs hss b hb
  have hs0 : 0 ≤ s := (norm_nonneg b).trans hb
  have hT0 : 0 ≤ T := hε0.le.trans hεT.le
  have h1 : ‖q.eval b‖ ≤ T := norm_eval_le_of_coeff_mul_pow_le hs0 hT0 (fun i => by
    by_cases hi : i ∈ Finset.range (q.natDegree + 1)
    · exact (hs i hi).le
    · simp only [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]; exact hT0) hb
  simp only [q, eval_sub, eval_C] at h1
  exact (norm_sub_le_max_norm_sub _ (p.eval b) _).trans
    (max_le ((hp' b (hb.trans hss.le)).trans hεT.le) h1)

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

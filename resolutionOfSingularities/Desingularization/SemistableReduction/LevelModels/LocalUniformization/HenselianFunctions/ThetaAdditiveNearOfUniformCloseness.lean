import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaPushOnChartCloseness
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_sub_lt_of_norm_sub_lt {x y z : Ω} {r : ℝ} (h1 : ‖x - y‖ < r) (h2 : ‖y - z‖ < r) : ‖x - z‖ < r := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem nnnorm_sub_le_of_nnnorm_sub_le {x y z : Ω} {r : ℝ≥0} (h1 : ‖x - y‖₊ ≤ r) (h2 : ‖y - z‖₊ ≤ r) : ‖x - z‖₊ ≤ r := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e, ← NNReal.coe_le_coe, coe_nnnorm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← coe_nnnorm]; exact_mod_cast h1
  · rw [← coe_nnnorm]; exact_mod_cast h2

theorem norm_eq_of_norm_sub_le_mul {x y : Ω} {θ : ℝ} (hθ : θ < 1) (h : ‖x - y‖ ≤ θ * ‖y‖) : ‖x‖ = ‖y‖ := by
  by_cases h0 : y = 0
  · rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at h
    rw [h, h0]
  · refine Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (h.trans_lt ?_)
    have : 0 < ‖y‖ := norm_pos_iff.2 h0
    nlinarith

set_option maxHeartbeats 1600000 in
theorem thetaAdditiveNear_of_nearPointUniformlyClose (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y)
    (hM : MovesPointsOverValuation Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : NearPointUniformlyClose Y) : ThetaAdditiveNear Y := by
  intro d hd ϑ hϑR
  have hϑ := isNormCompatiblePoint_of_thetaPushOnChart_eq hB Y hF hM hga hC hϑR
  have hdn : ∀ i, ‖d i‖ ≤ 1 := fun i => by
    rw [(Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hd).1 i]; simp
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPushOnChart.norm_shiftVar Y i).le
  have hcd : ∀ i, ‖(Y.c + d) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcn i) (hdn i))
  obtain ⟨hA1, hA2⟩ := thetaPushOnChart_close_thetaPushOnChart_add Y hF hga hϑ hϑR d hdn
  have hP : PreservesValuation (normValuation Ω) (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) :=
    fun _ => rfl
  have hG : IsGaussTuple (normValuation Ω) ((((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) :
      K →ₐ[k] Ω).fieldRange).val (Fin.append ![Y.u] (Y.s' + (Y.c + d))) (Fin.append ![Y.ru] 1) := by
    rw [ThetaPushOnChart.fieldRange_val_comp_inclusion Y]; exact isGaussTuple_gaussVariable_shiftParams_add Y hd
  obtain ⟨Q₃, hQn, -, hQe, -⟩ := hM ((adjoinParams K ![Y.u]).val) hP rfl (Y.s' + (Y.c + d)) hG
  obtain ⟨hB1, hB2⟩ := thetaPushOnChart_isClose_shifted_basePoint hB Y hF hga (Y.c + d) hcd Q₃ hQe
  obtain ⟨πB, hπB⟩ := exists_algHom_eq_thetaPushOnChart_restrictedPoint Y hF hga (Y.c + d) hcd
  obtain ⟨πA, hπA⟩ := exists_algHom_eq_thetaPushOnChart_of_isNormCompatiblePoint Y hF hga hϑ d hdn
  have hbB : ∀ f : X.C₁.R, πB f = thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring f.2⟩, f.2⟩ :=
    fun f => by rw [← hπB ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring f.2⟩, f.2⟩]
  have hbA : ∀ f : X.C₁.R, πA f = thetaPushOnChart X true ϑ Y.u d ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring f.2⟩, f.2⟩ :=
    fun f => by rw [← hπA ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring f.2⟩, f.2⟩]
  obtain ⟨θ₁, hθ₁, h₁⟩ := hC Q₃ hQn πB (fun f g hg => by rw [hbB]; exact hB1 _ g hg)
    (fun i f g hf hg => by rw [hbB]; exact hB2 i _ g hf hg)
  obtain ⟨θ₂, hθ₂, h₂⟩ := hC Q₃ hQn πA (fun f g hg => by rw [hbA]; exact norm_sub_lt_of_norm_sub_lt (hA1 _) (hB1 _ g hg))
    (fun i f g hf hg => by rw [hbA]; exact nnnorm_sub_le_of_nnnorm_sub_le (hA2 i _ hf) (hB2 i _ g hf hg))
  refine ⟨max (max θ₁ θ₂) 0, max_lt (max_lt hθ₁ hθ₂) one_pos, fun b => ?_⟩
  set g : adjoinParams K ![Y.u] := IntermediateField.inclusion le_sup_left (b : K) with hg
  have e₁ := h₁ ⟨((b : K) : Ω), b.2⟩ g rfl
  have e₂ := h₂ ⟨((b : K) : Ω), b.2⟩ g rfl
  rw [hπB] at e₁
  rw [hπA] at e₂
  have hq : ‖Q₃ g‖ = ‖thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) b‖ := (norm_eq_of_norm_sub_le_mul hθ₁ e₁).symm
  have hq0 : 0 ≤ ‖Q₃ g‖ := norm_nonneg _
  have e : thetaPushOnChart X true ϑ Y.u d b - thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) b =
      (thetaPushOnChart X true ϑ Y.u d b - Q₃ g) + -(thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) b - Q₃ g) := by ring
  rw [e, ← hq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact e₂.trans (mul_le_mul_of_nonneg_right ((le_max_right θ₁ θ₂).trans (le_max_left _ _)) hq0)
  · rw [norm_neg]
    exact e₁.trans (mul_le_mul_of_nonneg_right ((le_max_left θ₁ θ₂).trans (le_max_left _ _)) hq0)

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImagePreimageSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace AdjoinEmptyPoint

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe]; simp

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_inj]; simp

noncomputable abbrev adjoinEmpty (Y : PushedEmbedding X) : IntermediateField k Ω := adjoinParams (adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)

theorem adjoinEmpty_le_adjoinParams_gaussVariable (Y : PushedEmbedding X) : adjoinEmpty Y ≤ adjoinParams K ![Y.u] :=
  sup_le le_rfl ((adjoin_le_iff).2 (by rintro _ ⟨i, _⟩; exact i.elim0))

theorem adjoinParams_gaussVariable_le_adjoinEmpty (Y : PushedEmbedding X) : adjoinParams K ![Y.u] ≤ adjoinEmpty Y := le_sup_left

theorem mem_adjoinEmpty_of_mem_base (Y : PushedEmbedding X) {x : Ω} (hx : x ∈ K) : x ∈ adjoinEmpty Y :=
  adjoinParams_gaussVariable_le_adjoinEmpty Y ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hx)

theorem gaussVariable_mem_adjoinEmpty (Y : PushedEmbedding X) : Y.u ∈ adjoinEmpty Y := adjoinParams_gaussVariable_le_adjoinEmpty Y (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K ![Y.u] 0)

noncomputable def pointOnAdjoinEmpty (Y : PushedEmbedding X) : adjoinEmpty Y →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion (adjoinEmpty_le_adjoinParams_gaussVariable Y))

theorem pointOnAdjoinEmpty_apply (Y : PushedEmbedding X) (f' : adjoinEmpty Y) :
    pointOnAdjoinEmpty Y f' = Y.Q (IntermediateField.inclusion (adjoinEmpty_le_adjoinParams_gaussVariable Y) f') :=
  AlgHom.comp_apply _ _ _

theorem pointOnAdjoinEmpty_eq_embedding (Y : PushedEmbedding X) (f : adjoinParams K ![Y.u]) (f' : adjoinEmpty Y) (h : (f : Ω) = f') :
    pointOnAdjoinEmpty Y f' = Y.Q f := by
  rw [pointOnAdjoinEmpty_apply]
  congr 1
  exact Subtype.ext ((IntermediateField.coe_inclusion _ _).trans h.symm)

theorem pointOnAdjoinEmpty_gaussVariable (Y : PushedEmbedding X) : pointOnAdjoinEmpty Y ⟨Y.u, gaussVariable_mem_adjoinEmpty Y⟩ = Y.u := by
  rw [pointOnAdjoinEmpty_apply]; exact Y.Q_u _ rfl

theorem fieldRange_pointOnAdjoinEmpty (Y : PushedEmbedding X) : (pointOnAdjoinEmpty Y).fieldRange = Y.Q.fieldRange := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨⟨x, adjoinParams_gaussVariable_le_adjoinEmpty Y x.2⟩, pointOnAdjoinEmpty_eq_embedding Y x _ rfl⟩

theorem norm_gaussVariable_eq_radius (Y : PushedEmbedding X) : ‖Y.u‖ = Y.ru := by
  have h1 := Y.gauss.1 (Fin.castAdd _ 0)
  simp only [Fin.append_left, Matrix.cons_val_zero] at h1
  rw [NormedField.valuation_apply] at h1
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
  simpa using this

theorem norm_le_one_and_norm_sub_lt_one_of_mem_thirdChart (Y : PushedEmbedding X) (hY : PreservesCenterAndLowersCorank Y) (f : adjoinEmpty Y) (hf : (f : Ω) ∈ X.C₃.R) :
    ‖pointOnAdjoinEmpty Y f‖ ≤ 1 ∧ ‖pointOnAdjoinEmpty Y f - f‖ < 1 := by
  have hc := IntermediateField.coe_inclusion (adjoinEmpty_le_adjoinParams_gaussVariable Y) f
  have h := hY.1 (IntermediateField.inclusion (adjoinEmpty_le_adjoinParams_gaussVariable Y) f) (by rw [hc]; exact hf)
  rw [pointOnAdjoinEmpty_apply]
  rw [hc] at h
  exact ⟨h.1, h.2.2⟩

theorem normValuation_pointOnAdjoinEmpty_eq_one (Y : PushedEmbedding X) (hY : PreservesCenterAndLowersCorank Y) (f : adjoinEmpty Y) (hf : (f : Ω) ∈ X.C₃.R)
    (h1 : normValuation Ω f = 1) : normValuation Ω (pointOnAdjoinEmpty Y f) = 1 := by
  rw [normValuation_eq_one_iff] at h1 ⊢
  rw [← h1]
  exact norm_eq_of_norm_sub_lt (by rw [h1]; exact (norm_le_one_and_norm_sub_lt_one_of_mem_thirdChart Y hY f hf).2)

end
end AdjoinEmptyPoint
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

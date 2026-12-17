import Desingularization.SemistableReduction.StableCharts.ImagePreimageSubalgebras
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FieldRangeMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe]; simp

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_inj]; simp

noncomputable abbrev adjoinEmpty (Y : PushedEmbedding X) : IntermediateField k Ω := adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)

theorem adjoinEmpty_le_adjoinTuple_parameter (Y : PushedEmbedding X) : adjoinEmpty Y ≤ adjoinTuple K ![Y.u] :=
  sup_le le_rfl ((adjoin_le_iff).2 (by rintro _ ⟨i, _⟩; exact i.elim0))

theorem adjoinTuple_parameter_le_adjoinEmpty (Y : PushedEmbedding X) : adjoinTuple K ![Y.u] ≤ adjoinEmpty Y := le_sup_left

theorem mem_adjoinEmpty_of_mem (Y : PushedEmbedding X) {x : Ω} (hx : x ∈ K) : x ∈ adjoinEmpty Y :=
  adjoinTuple_parameter_le_adjoinEmpty Y ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx)

theorem parameter_mem_adjoinEmpty (Y : PushedEmbedding X) : Y.u ∈ adjoinEmpty Y := adjoinTuple_parameter_le_adjoinEmpty Y (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self K ![Y.u] 0)

noncomputable def restrictAdjoinEmpty (Y : PushedEmbedding X) : adjoinEmpty Y →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion (adjoinEmpty_le_adjoinTuple_parameter Y))

theorem restrictAdjoinEmpty_apply (Y : PushedEmbedding X) (f' : adjoinEmpty Y) :
    restrictAdjoinEmpty Y f' = Y.Q (IntermediateField.inclusion (adjoinEmpty_le_adjoinTuple_parameter Y) f') :=
  AlgHom.comp_apply _ _ _

theorem restrictAdjoinEmpty_eq_of_coe_eq (Y : PushedEmbedding X) (f : adjoinTuple K ![Y.u]) (f' : adjoinEmpty Y) (h : (f : Ω) = f') : restrictAdjoinEmpty Y f' = Y.Q f := by
  rw [restrictAdjoinEmpty_apply]
  congr 1
  exact Subtype.ext ((IntermediateField.coe_inclusion _ _).trans h.symm)

theorem restrictAdjoinEmpty_parameter (Y : PushedEmbedding X) : restrictAdjoinEmpty Y ⟨Y.u, parameter_mem_adjoinEmpty Y⟩ = Y.u := by
  rw [restrictAdjoinEmpty_apply]; exact Y.Q_u _ rfl

theorem fieldRange_restrictAdjoinEmpty (Y : PushedEmbedding X) : (restrictAdjoinEmpty Y).fieldRange = Y.Q.fieldRange := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨⟨x, adjoinTuple_parameter_le_adjoinEmpty Y x.2⟩, restrictAdjoinEmpty_eq_of_coe_eq Y x _ rfl⟩

theorem norm_parameter (Y : PushedEmbedding X) : ‖Y.u‖ = Y.ru := by
  have h1 := Y.gauss.1 (Fin.castAdd _ 0)
  simp only [Fin.append_left, Matrix.cons_val_zero] at h1
  rw [NormedField.valuation_apply] at h1
  have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
  simpa using this

theorem norm_restrictAdjoinEmpty_le_one_and_norm_sub_lt_one (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (f : adjoinEmpty Y) (hf : (f : Ω) ∈ X.C₃.R) :
    ‖restrictAdjoinEmpty Y f‖ ≤ 1 ∧ ‖restrictAdjoinEmpty Y f - f‖ < 1 := by
  have hc := IntermediateField.coe_inclusion (adjoinEmpty_le_adjoinTuple_parameter Y) f
  have h := hY.1 (IntermediateField.inclusion (adjoinEmpty_le_adjoinTuple_parameter Y) f) (by rw [hc]; exact hf)
  rw [restrictAdjoinEmpty_apply]
  rw [hc] at h
  exact ⟨h.1, h.2.2⟩

theorem normValuation_restrictAdjoinEmpty_eq_one (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (f : adjoinEmpty Y) (hf : (f : Ω) ∈ X.C₃.R)
    (h1 : normValuation Ω f = 1) : normValuation Ω (restrictAdjoinEmpty Y f) = 1 := by
  rw [normValuation_eq_one_iff] at h1 ⊢
  rw [← h1]
  exact norm_eq_of_norm_sub_lt (by rw [h1]; exact (norm_restrictAdjoinEmpty_le_one_and_norm_sub_lt_one Y hY f hf).2)

end
end FieldRangeMonomialization
end Desingularization.SemistableReduction.FormalFlows

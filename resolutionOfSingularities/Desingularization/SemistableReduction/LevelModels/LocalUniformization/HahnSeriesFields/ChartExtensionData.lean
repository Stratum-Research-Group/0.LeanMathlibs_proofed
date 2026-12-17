import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MovedEvaluationQuotients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationChartNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure ChartExtensionData (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] where
  L₁ : IntermediateField k Ω
  M : ℕ
  d : Fin M → Ω
  d0 : Fin M → Ω
  σ : L₁ →ₐ[k] Ω
  F : IntermediateField k Ω
  C : ValuationChart (normValuation Ω) F
  B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω
  hGd : IsGaussTuple (normValuation Ω) L₁.val d 1
  hGd0 : IsGaussTuple (normValuation Ω) F.val d0 1
  hσF : ∀ x, σ x ∈ F
  hFσ : ∀ y ∈ F, ∃ x, σ x = y
  hB₀L : ∀ x ∈ B₀, x ∈ L₁
  hB₀1 : ∀ x ∈ B₀, ‖x‖ ≤ 1
  hσB : ∀ x : L₁, (x : Ω) ∈ B₀ → ‖σ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖σ x‖ < 1)
  hCB : ∀ x : L₁, (x : Ω) ∈ B₀ → σ x ∈ C.R
  hCR : ∀ y ∈ C.R, ∃ g h : L₁, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧ ‖σ h‖ = 1 ∧ y = σ g / σ h

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

theorem baseRing_le_sourceField : D.B₀ ≤ D.L₁.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := fun x hx => D.hB₀L x hx

def embeddingOnBaseRing : D.B₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := (D.σ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion D.baseRing_le_sourceField)

theorem embeddingOnBaseRing_apply (b : D.B₀) : D.embeddingOnBaseRing b = D.σ ⟨b, D.hB₀L b b.2⟩ := rfl

theorem norm_params_eq_one : ∀ i, ‖D.d i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd
theorem norm_targetParams_eq_one : ∀ i, ‖D.d0 i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd0

theorem eval₂Hom_embedding_targetParams_injective : Function.Injective (eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0) := by
  let σF : D.L₁ →+* D.F := (D.σ : D.L₁ →+* Ω).codRestrict D.F.toSubalgebra D.hσF
  have hF : Function.Injective σF := σF.injective
  have e : ∀ q, eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0 q = eval₂Hom (D.F.val : D.F →+* Ω) D.d0 (map σF q) := by
    intro q; simp only [coe_eval₂Hom, eval₂_map]; rfl
  intro p q hpq
  rw [e, e] at hpq
  exact map_injective σF hF (PushedEmbedding.eval₂Hom_injective_of_isGaussTuple D.hGd0 (fun _ => one_pos) hpq)

theorem exists_extension_embedding_params : ∃ Q : adjoinParams D.L₁ D.d →ₐ[k] Ω, (∀ x : D.L₁, Q (IntermediateField.inclusion le_sup_left x) = D.σ x) ∧
    ∀ i, Q ⟨D.d i, PushedEmbedding.mem_adjoinParams D.L₁ D.d i⟩ = D.d0 i :=
  PushedEmbedding.exists_algHom_adjoinParams_extend D.σ (PushedEmbedding.eval₂Hom_injective_of_isGaussTuple D.hGd (fun _ => one_pos)) D.eval₂Hom_embedding_targetParams_injective

def extendedEmbedding : adjoinParams D.L₁ D.d →ₐ[k] Ω := Classical.choose D.exists_extension_embedding_params

theorem extendedEmbedding_eq_embedding (x : D.L₁) (y : adjoinParams D.L₁ D.d) (h : (y : Ω) = x) : D.extendedEmbedding y = D.σ x := by
  have := (Classical.choose_spec D.exists_extension_embedding_params).1 x
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_eq_targetParams (i) (y : adjoinParams D.L₁ D.d) (h : (y : Ω) = D.d i) : D.extendedEmbedding y = D.d0 i := by
  have := (Classical.choose_spec D.exists_extension_embedding_params).2 i
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_injective : Function.Injective D.extendedEmbedding := D.extendedEmbedding.toRingHom.injective

def evalParams : MvPolynomial (Fin D.M) D.B₀ →+* adjoinParams D.L₁ D.d :=
  eval₂Hom ((IntermediateField.inclusion (le_sup_left : D.L₁ ≤ adjoinParams D.L₁ D.d) : D.L₁ →+* adjoinParams D.L₁ D.d).comp
    (show D.B₀ →+* D.L₁ from (Subalgebra.inclusion D.baseRing_le_sourceField).toRingHom)) fun i => ⟨D.d i, PushedEmbedding.mem_adjoinParams D.L₁ D.d i⟩

theorem coe_evalParams (p : MvPolynomial (Fin D.M) D.B₀) : ((D.evalParams p : adjoinParams D.L₁ D.d) : Ω) = evalAlgHom D.B₀ D.d p := by
  have : ((adjoinParams D.L₁ D.d).val : adjoinParams D.L₁ D.d →+* Ω).comp D.evalParams = (evalAlgHom D.B₀ D.d : MvPolynomial (Fin D.M) D.B₀ →+* Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro b; simp [evalParams, evalAlgHom_C]; rfl
    · intro i; simp [evalParams, evalAlgHom_X]
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

theorem extendedEmbedding_evalParams (p : MvPolynomial (Fin D.M) D.B₀) : D.extendedEmbedding (D.evalParams p) = evalMovedHom D.embeddingOnBaseRing D.d0 p := by
  have : (D.extendedEmbedding : adjoinParams D.L₁ D.d →+* Ω).comp D.evalParams = evalMovedHom D.embeddingOnBaseRing D.d0 := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, evalParams, eval₂Hom_C, evalMovedHom_C]
      exact D.extendedEmbedding_eq_embedding _ _ rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, evalParams, eval₂Hom_X', evalMovedHom_X]
      exact D.extendedEmbedding_eq_targetParams i _ rfl
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

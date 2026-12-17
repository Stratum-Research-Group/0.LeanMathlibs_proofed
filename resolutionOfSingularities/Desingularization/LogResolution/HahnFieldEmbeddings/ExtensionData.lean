import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraAdjoinExtension
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
import Desingularization.LogResolution.StableChartRefinement.NormOnCenterRing
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure ExtensionData (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] where
  L₁ : IntermediateField k Ω
  M : ℕ
  d : Fin M → Ω
  d0 : Fin M → Ω
  σ : L₁ →ₐ[k] Ω
  F : IntermediateField k Ω
  C : ValuationChart (normValuation Ω) F
  B₀ : Subalgebra k Ω
  hGd : IsGaussTuple (normValuation Ω) L₁.val d 1
  hGd0 : IsGaussTuple (normValuation Ω) F.val d0 1
  hσF : ∀ x, σ x ∈ F
  hFσ : ∀ y ∈ F, ∃ x, σ x = y
  hB₀L : ∀ x ∈ B₀, x ∈ L₁
  hB₀1 : ∀ x ∈ B₀, ‖x‖ ≤ 1
  hσB : ∀ x : L₁, (x : Ω) ∈ B₀ → ‖σ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖σ x‖ < 1)
  hCB : ∀ x : L₁, (x : Ω) ∈ B₀ → σ x ∈ C.R
  hCR : ∀ y ∈ C.R, ∃ g h : L₁, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧ ‖σ h‖ = 1 ∧ y = σ g / σ h

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem baseSubalgebra_le_sourceField : D.B₀ ≤ D.L₁.toSubalgebra := fun x hx => D.hB₀L x hx

def embeddingOnBase : D.B₀ →ₐ[k] Ω := D.σ.comp (Subalgebra.inclusion D.baseSubalgebra_le_sourceField)

theorem embeddingOnBase_apply (b : D.B₀) : D.embeddingOnBase b = D.σ ⟨b, D.hB₀L b b.2⟩ := rfl

theorem norm_gaussVars : ∀ i, ‖D.d i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd
theorem norm_targetGaussVars : ∀ i, ‖D.d0 i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd0

theorem injective_eval₂Hom_targetGaussVars : Function.Injective (eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0) := by
  let σF : D.L₁ →+* D.F := (D.σ : D.L₁ →+* Ω).codRestrict D.F.toSubalgebra D.hσF
  have hF : Function.Injective σF := σF.injective
  have e : ∀ q, eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0 q = eval₂Hom (D.F.val : D.F →+* Ω) D.d0 (map σF q) := by
    intro q; simp only [coe_eval₂Hom, eval₂_map]; rfl
  intro p q hpq
  rw [e, e] at hpq
  exact map_injective σF hF (PushedPoint.eval₂Hom_injective_of_isGaussTuple D.hGd0 (fun _ => one_pos) hpq)

theorem exists_algHom_extending_embedding : ∃ Q : adjoinTuple D.L₁ D.d →ₐ[k] Ω, (∀ x : D.L₁, Q (IntermediateField.inclusion le_sup_left x) = D.σ x) ∧
    ∀ i, Q ⟨D.d i, PushedPoint.mem_adjoinTuple D.L₁ D.d i⟩ = D.d0 i :=
  PushedPoint.exists_extend_algHom_adjoinTuple_of_injective D.σ (PushedPoint.eval₂Hom_injective_of_isGaussTuple D.hGd (fun _ => one_pos)) D.injective_eval₂Hom_targetGaussVars

def extendedEmbedding : adjoinTuple D.L₁ D.d →ₐ[k] Ω := Classical.choose D.exists_algHom_extending_embedding

theorem extendedEmbedding_apply_of_eq_coe (x : D.L₁) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = x) : D.extendedEmbedding y = D.σ x := by
  have := (Classical.choose_spec D.exists_algHom_extending_embedding).1 x
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_apply_of_eq_gaussVars (i) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = D.d i) : D.extendedEmbedding y = D.d0 i := by
  have := (Classical.choose_spec D.exists_algHom_extending_embedding).2 i
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_injective : Function.Injective D.extendedEmbedding := D.extendedEmbedding.toRingHom.injective

def evalGaussVars : MvPolynomial (Fin D.M) D.B₀ →+* adjoinTuple D.L₁ D.d :=
  eval₂Hom ((IntermediateField.inclusion (le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) : D.L₁ →+* adjoinTuple D.L₁ D.d).comp
    (Subalgebra.inclusion D.baseSubalgebra_le_sourceField : D.B₀ →+* D.L₁)) fun i => ⟨D.d i, PushedPoint.mem_adjoinTuple D.L₁ D.d i⟩

theorem coe_evalGaussVars (p : MvPolynomial (Fin D.M) D.B₀) : ((D.evalGaussVars p : adjoinTuple D.L₁ D.d) : Ω) = aevalOverSubalgebra D.B₀ D.d p := by
  have : ((adjoinTuple D.L₁ D.d).val : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussVars = (aevalOverSubalgebra D.B₀ D.d : MvPolynomial (Fin D.M) D.B₀ →+* Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro b; simp [evalGaussVars, aevalOverSubalgebra_C]; rfl
    · intro i; simp [evalGaussVars, aevalOverSubalgebra_X]
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

theorem extendedEmbedding_evalGaussVars (p : MvPolynomial (Fin D.M) D.B₀) : D.extendedEmbedding (D.evalGaussVars p) = evalAlongAlgHom D.embeddingOnBase D.d0 p := by
  have : (D.extendedEmbedding : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussVars = evalAlongAlgHom D.embeddingOnBase D.d0 := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussVars, eval₂Hom_C, evalAlongAlgHom_C]
      exact D.extendedEmbedding_apply_of_eq_coe _ _ rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussVars, eval₂Hom_X', evalAlongAlgHom_X]
      exact D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

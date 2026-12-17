import Desingularization.SemistableReduction.EquivariantFamilies.EvalMappedQuotient
import Desingularization.SemistableReduction.StableCharts.FieldRangeOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.NormBoundsOnLocalRing
import Desingularization.SemistableReduction.StableCharts.GaussTupleEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting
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
  C : MonomialChart (normValuation Ω) F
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

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

theorem integralSubalgebra_le_sourceField : D.B₀ ≤ D.L₁.toSubalgebra := fun x hx => D.hB₀L x hx

def restrictEmbedding : D.B₀ →ₐ[k] Ω := D.σ.comp (Subalgebra.inclusion D.integralSubalgebra_le_sourceField)

theorem restrictEmbedding_apply (b : D.B₀) : D.restrictEmbedding b = D.σ ⟨b, D.hB₀L b b.2⟩ := rfl

theorem norm_gaussParameters : ∀ i, ‖D.d i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd
theorem norm_targetGaussParameters : ∀ i, ‖D.d0 i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd0

theorem injective_eval₂Hom_targetGaussParameters : Function.Injective (eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0) := by
  let σF : D.L₁ →+* D.F := (D.σ : D.L₁ →+* Ω).codRestrict D.F.toSubalgebra D.hσF
  have hF : Function.Injective σF := σF.injective
  have e : ∀ q, eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0 q = eval₂Hom (D.F.val : D.F →+* Ω) D.d0 (map σF q) := by
    intro q; simp only [coe_eval₂Hom, eval₂_map]; rfl
  intro p q hpq
  rw [e, e] at hpq
  exact map_injective σF hF (PushedEmbedding.eval₂Hom_injective_of_isGaussTuple D.hGd0 (fun _ => one_pos) hpq)

theorem exists_algHom_extend_embedding : ∃ Q : adjoinTuple D.L₁ D.d →ₐ[k] Ω, (∀ x : D.L₁, Q (IntermediateField.inclusion le_sup_left x) = D.σ x) ∧
    ∀ i, Q ⟨D.d i, PushedEmbedding.mem_adjoinTuple D.L₁ D.d i⟩ = D.d0 i :=
  PushedEmbedding.exists_algHom_adjoinTuple_extend D.σ (PushedEmbedding.eval₂Hom_injective_of_isGaussTuple D.hGd (fun _ => one_pos)) D.injective_eval₂Hom_targetGaussParameters

def extendedMap : adjoinTuple D.L₁ D.d →ₐ[k] Ω := Classical.choose D.exists_algHom_extend_embedding

theorem extendedMap_eq_embedding (x : D.L₁) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = x) : D.extendedMap y = D.σ x := by
  have := (Classical.choose_spec D.exists_algHom_extend_embedding).1 x
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedMap_eq_targetGaussParameters (i) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = D.d i) : D.extendedMap y = D.d0 i := by
  have := (Classical.choose_spec D.exists_algHom_extend_embedding).2 i
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedMap_injective : Function.Injective D.extendedMap := D.extendedMap.toRingHom.injective

def evalGaussParameters : MvPolynomial (Fin D.M) D.B₀ →+* adjoinTuple D.L₁ D.d :=
  eval₂Hom ((IntermediateField.inclusion (le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) : D.L₁ →+* adjoinTuple D.L₁ D.d).comp
    (Subalgebra.inclusion D.integralSubalgebra_le_sourceField : D.B₀ →+* D.L₁)) fun i => ⟨D.d i, PushedEmbedding.mem_adjoinTuple D.L₁ D.d i⟩

theorem coe_evalGaussParameters (p : MvPolynomial (Fin D.M) D.B₀) : ((D.evalGaussParameters p : adjoinTuple D.L₁ D.d) : Ω) = evalAt D.B₀ D.d p := by
  have : ((adjoinTuple D.L₁ D.d).val : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussParameters = (evalAt D.B₀ D.d : MvPolynomial (Fin D.M) D.B₀ →+* Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro b; simp [evalGaussParameters, evalAt_C]; rfl
    · intro i; simp [evalGaussParameters, evalAt_X]
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

theorem extendedMap_evalGaussParameters (p : MvPolynomial (Fin D.M) D.B₀) : D.extendedMap (D.evalGaussParameters p) = evalMapped D.restrictEmbedding D.d0 p := by
  have : (D.extendedMap : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussParameters = evalMapped D.restrictEmbedding D.d0 := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussParameters, eval₂Hom_C, evalMapped_C]
      exact D.extendedMap_eq_embedding _ _ rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussParameters, eval₂Hom_X', evalMapped_X]
      exact D.extendedMap_eq_targetGaussParameters i _ rfl
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions

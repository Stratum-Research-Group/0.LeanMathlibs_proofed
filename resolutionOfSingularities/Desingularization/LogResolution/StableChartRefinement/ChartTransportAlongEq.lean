import Desingularization.LogResolution.StableChartRefinement.FlowConfigurationAppend
import Desingularization.LogResolution.StableChartRefinement.TranslationCoeffUniqueness
import Desingularization.LogResolution.StableChartRefinement.AppendExponents
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {F₁ F₂ : IntermediateField k Ω}

irreducible_def chartOfEq (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) : ValuationChart (normValuation Ω) F₂ := h ▸ C

theorem hasMonomialDenominators_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : Subalgebra k Ω) :
    (chartOfEq h C).HasMonomialDenominators A ↔ C.HasMonomialDenominators A := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem isAdaptedMonomial_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (ψ : Ω) :
    (chartOfEq h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem isStableAt_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) :
    IsStableAt κg (chartOfEq h C) a g ↔ IsStableAt κg C a g := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem scaledCoeffsIntegral_axisOfEq_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : FormalFlow F₁) (z : Ω) :
    ScaledCoeffsIntegral (axisOfEq h A) (chartOfEq h C) z ↔ ScaledCoeffsIntegral A C z := by
  rw [chartOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem existsScaledCoeffUnit_axisOfEq_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : FormalFlow F₁) (z : Ω) :
    ExistsScaledCoeffUnit (axisOfEq h A) (chartOfEq h C) z ↔ ExistsScaledCoeffUnit A C z := by
  rw [chartOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem axisOfEq_axisOfEq_symm (h : F₁ = F₂) (A : FormalFlow F₂) : axisOfEq h (axisOfEq h.symm A) = A := by
  rw [axisOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem apply_eq_self_of_mem_adjoinTuple (g : Ω ≃ₐ[k] Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    (hK : ∀ f ∈ K₀, g f = f) (hT : ∀ i, g (T i) = T i) : ∀ f ∈ adjoinTuple K₀ T, g f = f := by
  intro f hf
  let E : IntermediateField k Ω :=
    { carrier := {x | g x = x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, hx, hy]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, hx, hy]
      algebraMap_mem' := fun c => by simp
      inv_mem' := fun x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_inv₀, hx] }
  have hle : adjoinTuple K₀ T ≤ E := sup_le (fun x hx => hK x hx)
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hT i))
  exact hle hf

theorem adjoinTuple_adjoinTuple_append_single (K₀ : IntermediateField k Ω) {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω)
    (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, sup_assoc, ← IntermediateField.adjoin_union, ← IntermediateField.adjoin_union,
    range_fin_append, range_fin_append, Set.union_assoc]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

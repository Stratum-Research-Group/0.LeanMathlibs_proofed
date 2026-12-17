import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FlowConfigurationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionUniquenessOnAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
                                                                            
                                                                                                                
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F₁ F₂ : IntermediateField k Ω}

irreducible_def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₂ := h ▸ C

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialDenominatorsOver_chartCast_iff (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C).HasMonomialDenominatorsOver A ↔ C.HasMonomialDenominatorsOver A := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isAdaptedMonomial_chartCast_iff (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) (ψ : Ω) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_iff (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C) a g ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a g := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.flowCoeffsIntegral_cast_iff (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow F₁) (z : Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C) z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A C z := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasUnitFlowCoeff_cast_iff (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow F₁) (z : Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h A) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C) z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A C z := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_axisCast_symm (h : F₁ = F₂) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow F₂) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast h.symm A) = A := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_def]
  subst h
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.apply_eq_self_of_mem_adjoinParams (g : Ω ≃ₐ[k] Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    (hK : ∀ f ∈ K₀, g f = f) (hT : ∀ i, g (T i) = T i) : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, g f = f := by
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
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ E := sup_le (fun x hx => hK x hx)
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hT i))
  exact hle hf

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_append_singleton_assoc (K₀ : IntermediateField k Ω) {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω) (u : Fin s → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u) := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams]
  rw [sup_assoc, sup_assoc, ← IntermediateField.adjoin_union, ← IntermediateField.adjoin_union,
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_append, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_append, Set.union_assoc]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

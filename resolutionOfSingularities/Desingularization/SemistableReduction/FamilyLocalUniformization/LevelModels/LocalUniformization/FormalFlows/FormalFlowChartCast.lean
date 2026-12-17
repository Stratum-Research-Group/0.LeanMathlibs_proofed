import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.TightRadiusWitness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem FormalFlowExtension.exists_formalFlow_of_castChart {L L' : IntermediateField k Ω} (h : L = L') (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)
    (R : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L') (hR : R = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castChart h C) :
    ∃ A₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L', A₁.Sg = A.Sg ∧ A₁.cap = A.cap ∧
      (∀ (f : L) (f' : L') (e : ℕ), (f : Ω) = f' → A₁.coeff e f' = A.coeff e f) ∧
      (∀ (f : L) (f' : L'), (f : Ω) = f' → A.τ f = PowerSeries.C f → A₁.τ f' = PowerSeries.C f') ∧
      R.R = C.R ∧ (∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, R.HasMonomialDenominatorsOver B ↔ C.HasMonomialDenominatorsOver B) ∧
      (∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A₁ R z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A C z) ∧ (∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A₁ R z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A C z) := by
  subst hR
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap h A, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap_axisRing h A, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap_radiusBound h A, ?_, ?_,
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castChart_ring h C, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castChart_hasMonomialDenominatorsOver_iff h C, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.flowCoeffsIntegral_castExpansionMap_iff h A C,
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.hasUnitFlowCoeff_castExpansionMap_iff h A C⟩
  · intro f f' e hf
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap_coeff h A f f' hf e
  · intro f f' hf hA
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap_toPowerSeries_eq_C h A f f' hf hA

theorem FormalFlowExtension.exists_isExtendedBy_of_eq {L L₁ L₂ : IntermediateField k Ω} (A₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    {Z Z' : Set Ω} (hZ : Z = Z') (Ap : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) (hA : A₀.IsExtendedBy h₁ Z Ap) :
    ∃ A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₂, A₀.IsExtendedBy h₂ Z' A' ∧ A'.Sg = Ap.Sg := by
  subst hZ
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap h Ap, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.isExtendedBy_castExpansionMap A₀ h h₁ h₂ _ Ap hA, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap_axisRing h Ap⟩

theorem FormalFlowExtension.centerSubalgebra_sup_adjoin_eq (S : Set Ω) (u : Ω) (Rb Ru RZ : Set Ω) (h : RZ = Rb ∪ Ru) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert u Rb)) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ru) =
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert u RZ)) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_sup_centerSubalgebra, sup_assoc, ← Algebra.adjoin_union, h, Set.insert_union]

theorem FormalFlowExtension.image_comp_inclusion_eq {L L' : IntermediateField k Ω} (h : L ≤ L') (g : L' → Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : ∀ x ∈ (S : Set Ω), x ∈ L) :
    (fun f : L' => g f) '' {f | (f : Ω) ∈ S} = (fun f : L => g (inclusion h f)) '' {f | (f : Ω) ∈ S} := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨f, hS _ hf⟩, hf, congrArg g (Subtype.ext ?_)⟩
    rw [IntermediateField.coe_inclusion]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨inclusion h f, ?_, rfl⟩
    show ((inclusion h f : L') : Ω) ∈ S
    rw [IntermediateField.coe_inclusion]
    exact hf

end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

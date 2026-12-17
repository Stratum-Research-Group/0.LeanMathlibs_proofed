import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealFiniteSpan
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isCoherentIdealSheaf_integralClosureIdeal (hB : SpecLocalizationProperties vk) (hR : Desingularization.SemistableReduction.FiniteNormalization.NormalizationIsFG vk (RatFunc K))
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1)
    {W : ModelSpace vk K} {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) : IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) := by
  intro A hA hAW
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, hf0⟩, hJS⟩ := hJ A hA hAW
  have hN : IsNormal A := hA.2.2
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosureIdeal_subset_radical hB hN hSA hx).1
  obtain ⟨T, hTS, hTf, hTe⟩ :=
    hB.fin_span (IntegralClosureIdealFinite.exists_finite_span_eq_span_integralClosureIdeal hB hR hΛ hA hSf hSA ⟨f0, hf0S, hf0⟩) hsub
  have hTe' : (Submodule.span A T : Set K) = Submodule.span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S) := hTe
  refine ⟨T, hTf, hTS.trans hsub, ?_, fun R hR => ?_⟩
  · by_contra hc
    push Not at hc
    have h0 : f0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
      rw [hTe, (span_integralClosureIdeal_eq_and_idem hB).1]
      exact (span_integralClosureIdeal_eq_and_idem hB).2.2.1 (Submodule.subset_span hf0S)
    have h0' : f0 ∈ Submodule.span A T := h0
    rw [Submodule.span_eq_bot.2 hc] at h0'
    exact hf0 ((Submodule.mem_bot A).1 h0')
  · have hloc := (hB.spec_iff.1 hR).2
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T
    rw [hJS R hR, (span_integralClosureIdeal_eq_and_idem hB).2.1, integralClosureIdeal_eq_span_of_isLocalizationOf hB hloc]
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [← span_span_of_le hloc.1 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S), ← span_span_of_le hloc.1 T, hTe']

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal

end

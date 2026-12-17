import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselRootGenerator
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_primitive_element_henselization (hB : HenselizationIsImmediateField k Ω w) (F : IntermediateField k Ω) (s : Finset Ω)
    (hs : (↑s : Set Ω) ⊆ henselization w F) : ∃ c ∈ henselization w F, ∀ x ∈ s, x ∈ F ⊔ k⟮c⟯ := by
  obtain ⟨⟨E, hE⟩, hFE, -, -⟩ := hB F
  have hsep : ∀ x ∈ (s : Set Ω), IsSeparable F x := fun x hx => (hs hx).1
  let K : IntermediateField F Ω := adjoin F (s : Set Ω)
  have : FiniteDimensional F K := finiteDimensional_adjoin (fun x hx => (hsep x hx).isIntegral)
  have : Algebra.IsSeparable F K := (isSeparable_adjoin_iff_isSeparable F Ω).2 hsep
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hK : adjoin F {(α : Ω)} = K := by rw [← lift_adjoin_simple, hα, lift_top]
  have hKE : restrictScalars k K ≤ E := by
    rw [restrictScalars_adjoin_eq_sup]
    refine sup_le (fun x hx => ?_) (adjoin_le_iff.2 (fun x hx => ?_))
    · rw [← SetLike.mem_coe, hE]; exact hFE hx
    · rw [hE]; exact hs hx
  refine ⟨α, ?_, fun x hx => ?_⟩
  · rw [← hE]; exact hKE ((mem_restrictScalars k).2 α.2)
  · rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars, hK]
    exact subset_adjoin F _ hx

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement

import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem contractionFinitelyGenerated_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate.ContractionFinitelyGenerated vk := by
  intro K _ _ z ξ hz hξ S _ _ _
  have hle : z ≤ ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ
  refine exists_finite_eq_span_of_isNoetherianRing (hD.isNoetherianRing_of_isPoint z hz) _ (fun f hf => hf.1) ⟨z.zero_mem, Submodule.zero_mem _⟩
    (fun x hx y hy => ⟨z.add_mem hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩) (fun a ha x hx => ⟨z.mul_mem ha hx.1, ?_⟩)
  have hsm := Submodule.smul_mem (Submodule.span ξ S) (⟨a, hle ha⟩ : ξ) hx.2
  rwa [Algebra.smul_def] at hsm

theorem contractionFinitelyGenerated_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate.ContractionFinitelyGenerated vk :=
  fun _ _ _ _ L => contractionFinitelyGenerated_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals

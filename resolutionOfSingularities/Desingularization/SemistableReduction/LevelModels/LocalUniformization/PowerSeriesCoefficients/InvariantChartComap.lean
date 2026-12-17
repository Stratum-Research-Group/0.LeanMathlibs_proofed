import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedPower
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComapNormalizationAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem invariantChartComapIsChart_of_specLocalization (hb : SpecLocalizationProperties vk) : InvariantChartComapIsChart vk := by
  intro K K' _ _ _ _ i μ E M c ht _ hM hE hinv hu
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hc := WeightGenerators.ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨H, hH, hHE⟩ := WeightGenerators.exists_homogeneous_generators i μ hμ hinv hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin vk.integer (Set.range (fun t : H => (t : K'))) = E := by
    have hrange : Set.range (fun t : H => (t : K')) = (H : Set K') := by
      ext x
      simp
    rw [hrange, hHE]
  refine ⟨⟨WeightGenerators.fg_comap i μ hμ ht hh hE' hM hu, WeightGenerators.exists_mem_comap_eq_div i μ ht hE hinv hM hu, fun x hx => ?_⟩,
    fun l => WeightGenerators.exists_finite_span_hasWeight_eq hb i μ hμ ht hinv hh hE' hM hu l,
    fun R' hR => WeightGenerators.comap_mem_spec_comap hb i μ ht hinv hM hu hR, fun C => WeightGenerators.comap_normalization_adjoin_eq i μ hμ ht hM hc C⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap (i.restrictScalars vk.integer) →ₐ[vk.integer] E :=
    ((i.restrictScalars vk.integer).comp
      (E.comap (i.restrictScalars vk.integer)).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

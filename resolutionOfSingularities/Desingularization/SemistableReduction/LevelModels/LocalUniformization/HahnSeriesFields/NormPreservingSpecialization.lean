import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CommonSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsNormPreservingSpecialization : ExistsNormPreservingSpecialization (X := X) (Y := Y) := by
  intro Z j hj _ hC hA hAk H
  classical
  have hB := henselianFunction_properties.{u}
  choose y z hy hz hyz using exists_eq_div_isGivenByHenselianFunction hB Z
  let g : gaussExtensionField Z × Bool → gaussExtensionField Z := fun q => if q.2 then z q.1 else y q.1
  obtain ⟨c, hc1, hc2, hc⟩ := exists_common_specialization_norm_eq hB Z j hj (H ×ˢ (Finset.univ : Finset Bool)) g (by
    rintro ⟨h, bb⟩ -
    cases bb
    · exact hy h
    · exact hz h)
  refine ⟨c, hc1, hc2, fun ϑ hϑ h hh => ?_⟩
  have e1 := hc (h, false) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  have e2 := hc (h, true) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  simp only [g, Bool.false_eq_true, if_false, if_true] at e1 e2
  rw [hyz h, map_div₀, map_div₀, norm_div, norm_div, e1, e2]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

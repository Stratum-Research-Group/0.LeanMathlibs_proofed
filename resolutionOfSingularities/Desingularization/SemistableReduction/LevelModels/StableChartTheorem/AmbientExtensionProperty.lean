import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem comap_normValuation_eq_valuation {kk : Type u} [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (hO : IsAmbientField g Ω) : (normValuation Ω).comap (algebraMap g.Eb Ω) = g.vE := by
  ext c
  have h := hO.compat c
  simpa [normValuation, NormedField.valuation_apply] using h

theorem isRankOneValuedFunctionField_restrictValuation {kk : Type u} [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (hO : IsAmbientField g Ω) (F : IntermediateField g.Eb Ω) (hF : Algebra.EssFiniteType g.Eb F) :
    Desingularization.SemistableReduction.TerminalPresentations.IsRankOneValuedFunctionField g.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F) := by
  have hc : (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F).comap (algebraMap g.Eb F) = g.vE := by
    rw [← comap_normValuation_eq_valuation g Ω hO]; rfl
  have hπ : (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F) (algebraMap g.Eb F g.π) = g.vE g.π := by
    rw [← hc]; rfl
  refine ⟨hF, by rw [hc]; exact g.ground, ?_⟩
  refine ⟨algebraMap g.Eb F g.π, ?_, ?_⟩
  · rw [hπ]; exact (Valuation.ne_zero_iff _).2 g.π_ne
  · rw [hπ]; exact ne_of_lt g.π_lt

theorem imagesExtensionPropertyOfAmbient : ImagesExtensionPropertyOfAmbient.{u} := by
  intro kk _ g Ω _ _ _ hO hE K₀ hK Q
  refine hE Q.fieldRange (isRankOneValuedFunctionField_restrictValuation g Ω hO _ ?_)
  exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjectiveField Q)).1 hK

end Desingularization.SemistableReduction.LevelSubrings

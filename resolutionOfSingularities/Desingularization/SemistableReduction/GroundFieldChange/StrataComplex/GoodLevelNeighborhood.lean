import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GoodDiscreteSubfield
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CoordinateDescent
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.GoodLevelOfLogChart

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts in
theorem exists_nbhd_goodLevel [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLib : PropertiesAtAllLevels g) (hDn : LogCoordDescendsToLevel.{u})
    (L : FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (hs : s.VerticalPointsBijective)
    (hF : IsFunctionField g K) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hAV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V) (hAL : IsChartDefinedOverForm L A) (R : Subalgebra g.vE.integer K) (hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hRv : IsVertical g R)
    (hGL : HasLogCoordOfLevel L R) :
    ∃ f ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' f → HasLogCoordOfLevel L R' := by
  classical
  have hB := hLib.specLocalizationProperties L.toDiscreteSubfieldOver
  have hVar := hLib.varietyProperties L.toDiscreteSubfieldOver
  obtain ⟨hA', hA'X⟩ := s.chart A hA hAV hAL
  have hspec : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, L.restrictSubalgebra R' ∈ spec (L.restrictSubalgebra A) := fun R' hR' =>
    hVar.chart_mem s.var hA'X (s.sub R' (hAV hR')) fun a ha => subfield_le_of_spec hR' ha
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hDn kk g K L R hF hRv (hs.1 R (hAV hRA) hRv) C he hy hW ht
  have hpA : L.uniformizerForm ∈ L.restrictSubalgebra A := (L.restrictSubalgebra A).algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
  have hGen : IsGeneratedOn (L.restrictSubalgebra A) L.uniformizerIdeal {L.uniformizerForm} := ⟨Set.singleton_subset_iff.2 hpA, fun _ _ => rfl⟩
  obtain ⟨s₁, hs₁A, hs₁U, a₀, hLC⟩ :=
    LogChartAxioms.logChartNearGoodPoint L.valuation (hLib.openE L.toDiscreteSubfieldOver) (hLib.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal (L.restrictSubalgebra A) (L.restrictSubalgebra R) hA' (hspec R hRA)
      ⟨{L.uniformizerForm}, Set.finite_singleton _, hGen⟩ C'
  have hA₂ := hB.away_chart hA' hs₁A hs₁U.2.1
  refine ⟨L.incl s₁, hs₁A, isUnitIn_inclusion_of_isUnitIn_restrict L R hs₁U, fun R' hR' hv' hU' => ?_⟩
  have hS₂ : L.restrictSubalgebra R' ∈ spec (away (L.restrictSubalgebra A) s₁) := by
    rw [hA₂.2]
    exact ⟨hspec R' hR', isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L R' hU'⟩
  obtain ⟨C₁⟩ := hG R' (hAV hR')
  exact goodLevel_of_isLogChart hLib L hF _ C'.e C'.monoid C'.y C'.W a₀ hLC R' hv' (hs.1 R' (hAV hR') hv') ⟨_, C₁.maxl.symm⟩ hS₂

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FreeParameters
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem good_uniformizerIdeal_descendedAlgebra_of_goodLevel (hDn : LogCoordDescendsToLevel.{u}) [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : IsFunctionField g K) (hv : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hG : HasLogCoordOfLevel L R) : HasLogCoordinates L.uniformizerIdeal (L.restrictSubalgebra R) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hG
  obtain ⟨C', -⟩ := hDn kk g K L R hF hv hP C h1 h2 h3 h4
  exact ⟨C'⟩

theorem goodLocus_properties_of_spread (hDn : LogCoordDescendsToLevel.{u}) [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLib : PropertiesAtAllLevels g) (L : FunctionFieldForm g K)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (hs : s.VerticalPointsBijective)
    (hF : IsFunctionField g K) (hGL : ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L R) (hne : ∃ R ∈ V, IsVertical g R) :
    (∀ S ∈ s.𝒳, L.uniformizerForm ∈ nonunitsIn S → S ∈ logCoordinatesLocus s) ∧ IsGoodModel (logCoordinatesLocus s) L.uniformizerIdeal (logCoordinatesLocus s) ∧
    (∀ R ∈ logCoordinatesLocus s, radical R (pullback (logCoordinatesLocus s) L.uniformizerIdeal R) = radical R {L.uniformizerForm}) ∧
    (∀ R ∈ logCoordinatesLocus s, L.uniformizerForm ∈ monomials (pullback (logCoordinatesLocus s) L.uniformizerIdeal) R) := by
  have hB := hLib.specLocalizationProperties L.toDiscreteSubfieldOver
  have hVar := hLib.varietyProperties L.toDiscreteSubfieldOver
  have hI := hLib.idealSheafProperties L.toDiscreteSubfieldOver
  have hvert : ∀ S ∈ s.𝒳, L.uniformizerForm ∈ nonunitsIn S → S ∈ logCoordinatesLocus s := by
    intro S hS hp
    obtain ⟨R, hR, hv, rfl⟩ := hs.2 S hS hp
    exact ⟨hS, good_uniformizerIdeal_descendedAlgebra_of_goodLevel hDn L R hF hv (hs.1 R hR hv) (hGL R hR hv)⟩
  have hopen : IsOpenSubspace (logCoordinatesLocus s) s.𝒳 := by
    refine ⟨fun S hS => hS.1, fun S hS => ?_⟩
    obtain ⟨A, hA, hSA, hAX⟩ := hVar.pt s.var hS.1
    have hpA : L.uniformizerForm ∈ A := uniformizerForm_mem_span_freeParameters L A
    obtain ⟨t, -, -, hc, hSt, hall⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus.exists_away_forall_hasLogCoordinates hB (LogChartAxioms.logChartNearGoodPoint L.valuation (hLib.openE L.toDiscreteSubfieldOver) (hLib.inf L.toDiscreteSubfieldOver))
      (LogChartAxioms.pointsOfLogChartGood L.valuation (hLib.openE L.toDiscreteSubfieldOver) (hLib.inf L.toDiscreteSubfieldOver)) (π := L.uniformizerIdeal) hA
      ⟨{L.uniformizerForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, fun _ _ => rfl⟩ hSA hS.2
    exact ⟨_, hc, hSt, fun R0 h0 => ⟨hAX (hall R0 h0).1, (hall R0 h0).2⟩⟩
  have hnon : (logCoordinatesLocus s).Nonempty := by
    obtain ⟨R, hR, hv⟩ := hne
    exact ⟨L.restrictSubalgebra R, s.sub R hR, good_uniformizerIdeal_descendedAlgebra_of_goodLevel hDn L R hF hv (hs.1 R hR hv) (hGL R hR hv)⟩
  have hvar : IsSeparatedVariety (logCoordinatesLocus s) := hVar.openVar L.FormField _ _ s.var hopen hnon
  have hidl : IsCoherentIdealSheaf (logCoordinatesLocus s) L.uniformizerIdeal := by
    intro A _ hAV
    have hpA : L.uniformizerForm ∈ A := uniformizerForm_mem_span_freeParameters L A
    exact ⟨{L.uniformizerForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, ⟨_, rfl, uniformizerForm_ne_freeParameters L⟩, fun _ _ => rfl⟩
  have hpull : ∀ R ∈ logCoordinatesLocus s, pullback (logCoordinatesLocus s) L.uniformizerIdeal R = L.uniformizerIdeal R :=
    fun R hR => hI.pull_self hvar hidl hR
  refine ⟨hvert, ⟨hvar, hidl, hvar, fun R hR => ⟨R, hR, le_rfl, fun _ h => h⟩, fun R hR => ?_⟩,
    fun R hR => ?_, fun R hR => ?_⟩
  · unfold HasLogCoordinates
    rw [hpull R hR]
    exact hR.2
  · rw [hpull R hR]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span R {L.uniformizerForm}
  · refine ⟨uniformizerForm_mem_span_freeParameters L R, uniformizerForm_ne_freeParameters L, ?_⟩
    rw [hpull R hR]
    intro z hz
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.span_subset_of_subset R (Set.singleton_subset_iff.2 (uniformizerForm_mem_span_freeParameters L R)) hz, 1, ?_⟩
    rw [pow_one]
    exact hz

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

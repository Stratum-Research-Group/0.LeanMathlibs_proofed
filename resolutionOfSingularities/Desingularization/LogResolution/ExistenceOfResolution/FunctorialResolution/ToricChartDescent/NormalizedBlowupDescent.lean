import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.ToroidalCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.NormalizationInvariant
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.CoveringByCharts
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinatesAway
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupChartsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.NormalizedBlowupDescent
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.normalized_blowup_descends_to_toric_chart_of_base (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hM0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialIdealIntersectColonPrime k)
    (hNI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant k) (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
    [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (p : ℕ) (T : K'')
    (E : Subalgebra k K'') (r : ℕ) (c f : K') (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f)
    (R : Subalgebra k K'') (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec E) (R'' : Subalgebra k K'') (hR'' : R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup {R} (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r))
    (hfR'' : algebraMap K' K'' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R'') :
    ∃ (A : Subalgebra k K') (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → K'ˣ) (α : Fin r → ℤ)
      (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α), (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'') := by
  have hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ExistsHomogeneousChartData k :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.existsHomogeneousChartData_of_coordinatesAway_of_dataAway hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.existsHomogeneousCoordinatesAway_of_krullDimLocalizationLeTrdegAddOne k hB hM0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.krullDimLocalizationLeTrdegAdd_of_chartAxioms k hB)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.existsHomogeneousDataAwayOfPrimeMemSpan hB)
  have hBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.NormalizedBlowupCoveredByCharts k := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.normalizedBlowupCoveredByCharts_of_gradedChartDecomposition k hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.gradedChartDecomposition_of_chartAxioms k hB)
  have hR''0 := hR''
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR''0
  rw [Set.mem_singleton_iff] at hR0
  subst hR0
  have hER : E ≤ R0 := ((hB.spec_iff).1 hR).2.1
  have hfR : algebraMap K' K'' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R0 :=
    ⟨hER hT.f_mem, fun h => hfR''.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hdom.1 h)⟩
  obtain ⟨s, hsE, hsR, ⟨H⟩⟩ := hH K' K'' p T E r c f hK hT R0 hR hfR
  have hs0 : algebraMap K' K'' s ≠ 0 := hsR.2.1
  have hT' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.invariantChartSetting_away hB hT hsE hs0
  have hR' : R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (algebraMap K' K'' s)) := by
    rw [(hB.away_chart hT.chart hsE hs0).2]
    exact ⟨hR, hsR⟩
  obtain ⟨-, g, hg, hR''g, -⟩ := hBl K' K'' p T _ r c f hK hT' H R0 hR' R'' hR''
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.descent_to_toric_chart_of_normalization_invariant k hB hNI K' K'' p T _ r c f hK hT' H g hg R'' hR''g hfR''

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.normalized_blowup_descends_to_toric_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.WeightedChartDescent.{u} p := by
  intro K' K'' _ _ _ _ _ _ _ _ T E' r0 c f hT R hR R'' hR'' hf
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.normalized_blowup_descends_to_toric_chart_of_base (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdealIntersectColonPrime_of_isNoetherianRing _)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.normalizationInvariant _) K' K'' p T E' r0 c f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.intLocalization_hypotheses p) hT R hR R'' hR'' hf

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.NormalizedBlowupDescent

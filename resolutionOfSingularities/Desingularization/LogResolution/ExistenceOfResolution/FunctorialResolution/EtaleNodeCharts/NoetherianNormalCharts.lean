import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.LocalizationFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NoetherianNormalCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNoetherian_of_isProper_tower {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {XX : Scheme.{u}}
    (q : XX ⟶ (R.T W).Y j) [IsProper q] : IsNoetherian XX := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isProper_tower_stage_projection R W
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_spec_int.{u}
  have := W.lft
  have := W.qc
  let s : XX ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} := q ≫ (R.T W).p j ≫ W.s
  have : IsLocallyNoetherian XX := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace XX := QuasiCompact.compactSpace_of_compactSpace s
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNormalScheme_of_canonicalNormalizedBlowup {p j : ℕ} {R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j} {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} {XX : Scheme.{u}}
    {q : XX ⟶ (R.T W).Y j} (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX := by
  obtain ⟨_, _, _, _, _, _, hN, _⟩ := hC.1
  exact hN

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.chart_isNoetherian (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsNoetherianOfNormalizedBlowup.{u} p := by
  intro j R W w _ XX q hC
  have : IsProper q := hC.2.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNoetherian_of_isProper_tower R W q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.vertical_locus_isClopen (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.VerticalLocusClopen.{u} p := by
  intro j R W w hS XX q hC
  have : IsNoetherian XX := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.chart_isNoetherian p j R W w hS XX q hC
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNormalScheme_of_canonicalNormalizedBlowup hC
  have hcl : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isClosed_vertical_locus XX (fun x => (hN x).1) p
  refine ⟨⟨hcl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isOpen_vertical_locus XX p⟩, ?_⟩
  exact (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support.isClosed).sdiff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isOpen_vertical_locus XX p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NoetherianNormalCharts

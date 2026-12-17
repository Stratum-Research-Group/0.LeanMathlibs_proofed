import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.BlowupCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartAtCenter end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartAtCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.NormalChartAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartAtCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.NormalChartAtCenter.existsNormalChartAtCenter (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsNormalChartAtCenter k := by
  intro K K' _ _ _ _ _ _ _ _ p _ mt tt F₀ l X' cB R1 hR1 hA0
  classical
  obtain ⟨⟨S, -, -, hSc, hXeq⟩, -⟩ := X'.F.var
  have hR1' := hR1
  rw [hXeq] at hR1'
  obtain ⟨A₂, hA₂S, hR1A₂⟩ := Set.mem_iUnion₂.1 hR1'
  obtain ⟨P, hP, rfl⟩ := hR1A₂
  obtain ⟨t, ht⟩ := cB.chart.1
  let G : Finset K' := t.image (algebraMap K K') ∪ Finset.univ.image X'.v
  have hGA0 : ∀ g ∈ G, g ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
      have hyA : y ∈ cB.A := by rw [← ht]; exact Algebra.subset_adjoin hy
      exact Algebra.subset_adjoin (Or.inl ⟨y, hyA, rfl⟩)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
      exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  obtain ⟨s, hs, hsG⟩ := exists_not_mem_mul_mem_of_mem_localizationAt A₂ P hP G (fun g hg => hA0 (hGA0 g hg))
  have hs0 := coe_ne_zero_of_not_mem hs
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₂ (s : K'), HomogeneousPrincipalNeighborhoods.isNormalAffineChart_adjoinInverse (hSc A₂ hA₂S) s.2 hs0, ?_, ?_, ?_⟩
  · rw [HomogeneousPrincipalNeighborhoods.spec_adjoinInverse s.2 hs0]
    intro R hR
    rw [hXeq]
    exact Set.mem_iUnion₂.2 ⟨A₂, hA₂S, hR.1⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables
    refine Algebra.adjoin_le ?_
    rintro x (⟨y, hy, rfl⟩ | ⟨a, rfl⟩)
    · have hy' : y ∈ Algebra.adjoin k (t : Set K) := by rw [ht]; exact hy
      have hm : algebraMap K K' y ∈ (Algebra.adjoin k (t : Set K)).map (IsScalarTower.toAlgHom k K K') :=
        ⟨y, hy', rfl⟩
      rw [AlgHom.map_adjoin] at hm
      refine Algebra.adjoin_le ?_ hm
      rintro z ⟨y', hy't, rfl⟩
      exact mem_adjoinInverse_of_mul_mem hs0 (hsG _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy't)))
    · exact mem_adjoinInverse_of_mul_mem hs0 (hsG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  · rw [HomogeneousPrincipalNeighborhoods.spec_adjoinInverse s.2 hs0]
    exact ⟨⟨P, hP, rfl⟩, isUnitIn_localizationAt_of_not_mem A₂ P hs⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.NormalChartAtCenter

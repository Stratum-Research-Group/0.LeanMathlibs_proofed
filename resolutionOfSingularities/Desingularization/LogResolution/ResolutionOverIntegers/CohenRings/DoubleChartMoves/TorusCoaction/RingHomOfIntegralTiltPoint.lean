import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ProductChartExtensionPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsRingHomOfIntegralTiltPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsRingHomOfIntegralTiltPoint Vp := by
  intro kb Kb _ _ _ τP Rb H
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint.isDomain Vp
  have inj : Function.Injective (algebraMap O (FractionRing O)) :=
    IsFractionRing.injective O (FractionRing O)
  choose c hc using H
  have hR : ∀ x : Rb, (x : Kb) ∈ τP.R := fun x => (hc x).1
  have key : ∀ x : Rb, algebraMap O (FractionRing O) (c x) = τP.η ⟨(x : Kb), hR x⟩ :=
    fun x => (hc x).2.symm
  refine ⟨{ toFun := c, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hc⟩
  · apply inj
    rw [key, map_one]
    have h1 : (⟨((1 : Rb) : Kb), hR 1⟩ : τP.R) = 1 := Subtype.ext (by simp)
    rw [h1, map_one]
  · intro x y
    apply inj
    rw [key, map_mul, key, key]
    have h2 : (⟨((x * y : Rb) : Kb), hR (x * y)⟩ : τP.R) = ⟨(x : Kb), hR x⟩ * ⟨(y : Kb), hR y⟩ :=
      Subtype.ext (by simp)
    rw [h2, map_mul]
  · apply inj
    rw [key, map_zero]
    have h3 : (⟨((0 : Rb) : Kb), hR 0⟩ : τP.R) = 0 := Subtype.ext (by simp)
    rw [h3, map_zero]
  · intro x y
    apply inj
    rw [key, map_add, key, key]
    have h4 : (⟨((x + y : Rb) : Kb), hR (x + y)⟩ : τP.R) = ⟨(x : Kb), hR x⟩ + ⟨(y : Kb), hR y⟩ :=
      Subtype.ext (by simp)
    rw [h4, map_add]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

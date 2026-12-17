import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ExtendWeightFamily
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusFiberCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductChartMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.productChartRing_eq_awayMixedLaurentExtension {p : ℕ} {π : IdealSheaf Λ K₁} {U : PointSpace Λ K₁} (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {r : ℕ}
    {I : Finset (Fin r)} {J : Finset (Fin zc.n)} (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (X : Fin r → K₂) (a : K₁) :
    productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc μ X) X = awayMixedLaurentExtension zc.A a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc μ X : Fin (r + 0) → K₂) := by
  rw [awayMixedLaurentExtension_eq_laurentChart, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.fiberCoordinate_eq_torusFiberCoords_localEquation]
  exact productChartRing_eq_laurentChart _ _ _ _ (fun i hi => by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, hi])

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm

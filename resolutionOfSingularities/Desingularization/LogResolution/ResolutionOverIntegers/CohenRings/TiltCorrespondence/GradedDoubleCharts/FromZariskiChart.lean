import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdaptedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.IsFromZariskiChart {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] {π : IdealSheaf Λ K} {U : PointSpace Λ K} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) : Prop :=
  ∃ (σ : Fin D.n ≃ Fin zc.n) (Φ : zc.S →+* D.S), (∀ l, l ∈ D.C.xs ↔ σ l ∈ zc.C.xs) ∧ (∀ l, D.C.α l = zc.C.α (σ l)) ∧
    (∀ l, Φ (zc.C.coord (σ l)) = D.C.coord l) ∧
    (∀ l ∈ D.C.xs, ((D.XR l : D.R) : K) = ((zc.xA (σ l) : zc.A) : K)) ∧
    (∀ (a : zc.A) (x : D.R) (s₀ : zc.S), (x : K) = (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
      D.ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
    spec D.R ⊆ spec zc.A

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

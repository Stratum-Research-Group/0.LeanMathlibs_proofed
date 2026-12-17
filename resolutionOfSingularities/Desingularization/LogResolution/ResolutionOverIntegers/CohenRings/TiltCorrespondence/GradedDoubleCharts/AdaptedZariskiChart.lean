import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime]

def IsAdaptedZariskiChart {Λ K₃ : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] {n r : ℕ} (F₃ : EquivariantBoundaryVariety Λ K₃ n)
    (AA : Subalgebra Λ K₃) (α : Fin r → ℕ) (X : Fin r → K₃)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X) : Prop :=
  IsHomogeneousZariskiChart F₃ zc ∧
  (∃ e : Fin r ↪ Fin zc.n, zc.C.xs = Finset.univ.map e ∧
    ∀ i, ((zc.xA (e i) : zc.A) : K₃) = X i ∧ zc.C.α (e i) = α i)

def IsAdaptedBoundaryCover {Λ K₃ : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] {n r : ℕ} (F₃ : EquivariantBoundaryVariety Λ K₃ n)
    (AA : Subalgebra Λ K₃) (α : Fin r → ℕ) (X : Fin r → K₃)
    (ZC : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X)) : Prop :=
  (∀ zc ∈ ZC, IsAdaptedZariskiChart F₃ AA α X zc) ∧
  ∀ R ∈ F₃.X, (1 : K₃) ∉ pullback F₃.X F₃.π R → ∃ zc ∈ ZC, R ∈ spec zc.A

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def TowerRetractOverNonHomogeneous (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K K₁ K₂ K₃ : Type u) [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂]
    [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
    [IsScalarTower Λ K₂ K₃] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] [FaithfulSMul Λ K₃] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂)
    (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃) (ι : K →ₐ[Λ] K₃)
    (X₃ : Fin r → K₃),
    IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA →
    (∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x))) →
    (∀ i, X₃ i = algebraMap K₂ K₃ (X i : K₂)) →
    HasSectionsOverHomogeneousCharts (p := p) F F₃ ι

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedPresentations
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  IsLocalRing

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.HasLogCoordinateCharts {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] {n r : ℕ} (F₂ : EquivariantBoundaryVariety Λ K₂ n) (α : Fin r → ℕ)
    {AA₀ : Subalgebra Λ K₂} (X : Fin r → AA₀) : Prop :=
  ∀ R ∈ F₂.X, (1 : K₂) ∉ pullback F₂.X F₂.π R →
    ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F₂.p (pullback F₂.X F₂.π) F₂.X, R ∈ spec zc.A ∧
      ∃ e : Fin r ↪ Fin zc.n, zc.C.xs = Finset.univ.map e ∧
        ∀ i, ((zc.xA (e i) : zc.A) : K₂) = (X i : K₂) ∧ zc.C.α (e i) = α i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

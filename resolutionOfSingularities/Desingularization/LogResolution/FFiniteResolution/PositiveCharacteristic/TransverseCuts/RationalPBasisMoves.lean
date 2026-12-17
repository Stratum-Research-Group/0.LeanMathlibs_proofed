import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RationalPBasis
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isRationalModulo_univ {σ : Type} {S : Set K} {t : K} {F : MvPowerSeries σ K} (h : IsRationalModulo S t F) :
    IsRationalModulo (Set.univ : Set K) t F := by
  obtain ⟨h, P, G, -, -, h0, -, e⟩ := h
  exact ⟨h, P, G, fun _ => trivial, fun _ => trivial, h0, fun _ => trivial, e⟩

theorem isPGenerating_of_isAffineChart (hp : 1 < ringExpChar K) {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) :
    IsPGenerating (⊤ : Subalgebra k K) (A : Set K) :=
  IsPGenerating.top_of_isFractionSubalgebra ⟨hp, fun _ h => h, fun f hf => Subring.subset_closure (Or.inr hf)⟩ hA.2.1

theorem movesPBasisRationally_of_radius_eq_zero (hp : 1 < ringExpChar K) {p : LocalPresentation k K} {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) (hAlg : p.IsAdaptedToChart A)
    (hT : p.T = 0) : LocalCubeCharts.MovesPBasisRationally k p.τ := by
  refine ⟨A, isPGenerating_of_isAffineChart hp hA, fun f hf => ?_⟩
  have h1 := hAlg.2.2.1 f hf 1
  rw [pow_one, hT] at h1
  exact isRationalModulo_univ h1

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RationalPBasis

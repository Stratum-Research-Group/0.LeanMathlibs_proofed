import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.EssentiallyFiniteResidueImage
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.NonnegOrthant
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueBasisWithExponent
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem prod_orderEmbOfFin {M : Type*} [CommMonoid M] {n : ℕ} (s : Finset (Fin n)) (f : Fin n → M) :
    ∏ j, f (s.orderEmbOfFin rfl j) = ∏ i ∈ s, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.prod_map]
  rfl

theorem exists_orderEmbOfFin_eq {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    ∃ j, s.orderEmbOfFin rfl j = i := by
  have hmem : i ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  exact hmem

theorem isResiduePBasisLift_residueImage (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) {d : ℕ} (WR : Fin d → R)
    (hres : IsResiduePBasisLift R (fun m => (WR m : K))) :
    IsResiduePBasisLift (residueImage ρ R) (fun m => restrictResidue ρ h (WR m)) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure.isResiduePBasisLift_residueImage hR hρ h WR hres
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.SmoothReduced
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_tiltCoordZeroLocus_iff (l : Fin n) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) :
    y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C l ↔ Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l) ∈ y.asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus, ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) y _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.asIdeal_eq_maximalIdeal_of_isClosed {O : Type u} [CommRing O] [IsLocalRing O] (x : Spec (CommRingCat.of O))
    (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O)))) : x.asIdeal = IsLocalRing.maximalIdeal O :=
  IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint (O : Type u) [CommRing O] [IsLocalRing O] : Spec (CommRingCat.of O) :=
  ⟨IsLocalRing.maximalIdeal O, (IsLocalRing.maximalIdeal.isMaximal O).isPrime⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isClosed_closedPoint (O : Type u) [CommRing O] [IsLocalRing O] : IsClosed ({_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O} : Set (Spec (CommRingCat.of O))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (IsLocalRing.maximalIdeal.isMaximal O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isNowhereDense_zeroLocus_of_flat {K B : Type u} [CommRing K] [IsDomain K] [CommRing B] [IsReduced B] (f : K →+* B)
    (hf : f.Flat) (x : K) (hx : x ≠ 0) : IsNowhereDense (PrimeSpectrum.zeroLocus {f x} : Set (PrimeSpectrum B)) := by
  rw [(PrimeSpectrum.isClosed_zeroLocus _).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨_, ⟨g, rfl⟩, hyg, hgZ⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy
    isOpen_interior
  have hsub : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B)) ⊆ PrimeSpectrum.zeroLocus {f x} :=
    hgZ.trans interior_subset
  have hbot : PrimeSpectrum.basicOpen (f x * g) = ⊥ := by
    ext z
    simp only [PrimeSpectrum.basicOpen_mul, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
      SetLike.mem_coe, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have h3 := hsub h2
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h3
    exact h1 h3
  have h0 : f x * g = 0 := IsReduced.eq_zero _ ((PrimeSpectrum.basicOpen_eq_bot_iff _).1 hbot)
  letI := f.toAlgebra
  haveI : Module.Flat K B := hf
  have hreg : IsSMulRegular K x := fun a b h => mul_left_cancel₀ hx h
  have hreg' := hreg.of_flat (S := B)
  have hg0 : g = 0 := hreg' (by
    show algebraMap K B x * g = algebraMap K B x * 0
    rw [mul_zero]
    exact h0)
  rw [hg0] at hyg
  simp at hyg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isReduced_tiltPairRing [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : IsReduced (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ) := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom.toAlgebra
  haveI : Algebra.Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_firstTiltHom C γ tb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint

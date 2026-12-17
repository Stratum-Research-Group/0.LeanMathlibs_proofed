import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.SupportAndIdeals
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.mem_support_iff_ideal_subset {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData)
    (z : Spec (CommRingCat.of R)) : z ∈ I.support ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I ⊆ ((show PrimeSpectrum R from z).asIdeal : Set R) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) (show z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1 from trivial)]
  erw [Spec_zeroLocus, PrimeSpectrum.mem_zeroLocus]
  apply Iff.of_eq
  congr 1
  ext r
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec
  constructor
  · intro h
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv r, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    have e2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) = x :=
      congrArg (fun f => CommRingCat.Hom.hom f x) (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
    show (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) ∈
      (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) : Set Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1))
    rw [e2]
    exact hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.SupportAndIdeals

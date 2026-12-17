import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LinearTruncation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.SeparatedUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.MovedPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {j : χ.S →+* WittVector p O}
    {Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (ρ : WittVector p O) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG ρ)) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext s
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedHom hG ρ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint_app_top_ne_zero {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {j : χ.S →+* WittVector p O}
    {Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (ρ : WittVector p O)
    (t : Γ(V, ⊤)) (ht : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop t ≠ 0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ).appTop t ≠ 0 := by
  intro h0
  apply ht
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedPoint χ hG ρ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_mem_basicOpen {V : Scheme.{u}} {D : Type u} [CommRing D] [IsDomain D]
    (f : Spec (CommRingCat.of D) ⟶ V) (t : Γ(V, ⊤)) (ht : f.appTop t ≠ 0) (z) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ f).base z ∈ V.basicOpen t := by
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ f) ⁻¹ᵁ V.basicOpen t = ⊤ := by
    rw [Scheme.preimage_basicOpen_top]
    apply Scheme.basicOpen_of_isUnit
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_app_top_isUnit D _ ht
  have : z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ f) ⁻¹ᵁ V.basicOpen t := by rw [h1]; trivial
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.mem_of_closedPoint_mem {X : Scheme.{u}} {D : Type u} [CommRing D] [IsLocalRing D] (f : Spec (CommRingCat.of D) ⟶ X)
    (W : X.Opens) (hc : f.base (closedPoint D) ∈ W) (z) : f.base z ∈ W := by
  have hs : z ⤳ closedPoint D := IsLocalRing.specializes_closedPoint (R := D) z
  exact (hs.map f.base.hom.continuous).mem_open W.isOpen hc

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.basicOpen_le_complement_support {X Y : Scheme.{u}} (f : X ⟶ Y) (t : Γ(Y, ⊤)) :
    X.basicOpen (f.appTop t) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap f) := by
  intro z hz
  show z ∉ (((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap f).support : Set _)
  rw [Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  have h1 := hz
  rw [← Scheme.preimage_basicOpen_top] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.not_mem_support_of_basicOpen {Y : Scheme.{u}} (t : Γ(Y, ⊤)) (y : Y) (hy : y ∈ Y.basicOpen t) :
    y ∉ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).support : Set Y) := by
  simp only [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  exact hy

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.MovedPoints

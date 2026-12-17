import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMoves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.exists_spec_map_ringEquiv_eq {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (z : Spec (CommRingCat.of R)) : ∃ z0 : Spec (CommRingCat.of R'),
      (Spec.map (CommRingCat.ofHom e.toRingHom)).base z0 = z := by
  refine ⟨(Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
  change PrimeSpectrum.comap _ z = z
  ext x
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.chartMovePreservesClopen (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMovePreservesClopen.{u} p := by
  intro sB Bs s X ρ UB hUB O _ _ _ Vp hAC _ χ χ' j j' hj hj' hM hz
  obtain ⟨χB, LB, γB, jB, jB', -, -, hB, hB', ⟨h1, e1⟩, ⟨h2, e2⟩, hS, -⟩ := hM
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hB.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hB'.2
  obtain ⟨z, hz⟩ := hz
  obtain ⟨z0, hz0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.exists_spec_map_ringEquiv_eq (Ideal.quotEquivOfEq h1) z
  let cp : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {jB (χB.C.equation p)})) :=
    IsLocalRing.closedPoint _
  let cp' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {jB' (χB.C.equation p)})) :=
    IsLocalRing.closedPoint _
  have hgB : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base z0 ∈ (UB : Set Bs.X.V) := by
    have h4 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base z0 = ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base
        ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h1).toRingHom)).base z0)) := by
      rw [← e1]; rfl
    rw [h4, hz0]
    exact hz
  have hcp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base cp ∈ (UB : Set Bs.X.V) :=
    ((IsLocalRing.specializes_closedPoint
      (R := WittVector p O ⧸ Ideal.span {jB (χB.C.equation p)}) z0).map
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).continuous).mem_closed hUB.isClosed hgB
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.specMap_closedPoint_eq_of_sameCentre Vp hAC χB jB jB' hB hB' hS
  have h3 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB').base cp' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base cp := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq]
    exact congrArg χB.c.base heq.symm
  refine ⟨(Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h2).toRingHom)).base cp', ?_⟩
  have h4 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB').base cp' = ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base
      ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h2).toRingHom)).base cp')) := by
    rw [← e2]; rfl
  show ρ.base _ ∈ (UB : Set Bs.X.V)
  rw [← h4, h3]
  exact hcp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMoves

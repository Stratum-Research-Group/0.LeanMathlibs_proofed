import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.OmegaThetaSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferOfRowReduction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialsBasis
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.linearCoefficient_eq_of_isGGMap {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    {Jg Jg' : S →+* MvPowerSeries (Fin n) (WittVector p O)} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg)
    (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg') (s : S) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg' s i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearPart_eq_basis_repr C j Jg h s i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearPart_eq_basis_repr C j Jg' h' s i]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.row_identity {M : ℕ} (jw Z E Lw jz Le ξ je ss' u : WittVector p O)
    (jb G Lb jg ss : Fin M → WittVector p O)
    (hL : jw * Z + Lw * jz = ∑ k, (jb k * G k + Lb k * jg k) + (je * E + Le * ξ)) (hu : jw * u = 1) :
    jw * ((Z - ss' * E) - ∑ k, (u * jb k) * (G k - ss k * E)) =
      ∑ k, Lb k * jg k - Lw * jz + Le * ξ + (je - jw * ss' + ∑ k, jb k * ss k) * E := by
  have h1 : jw * ∑ k, (u * jb k) * (G k - ss k * E) = ∑ k, jb k * G k - (∑ k, jb k * ss k) * E := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (jb k * (G k - ss k * E)) * hu
  have h2 : ∑ k, (jb k * G k + Lb k * jg k) = ∑ k, jb k * G k + ∑ k, Lb k * jg k :=
    Finset.sum_add_distrib
  rw [mul_sub, h1]
  rw [h2] at hL
  linear_combination hL

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.RowIdentity

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.UnitFactors
open KaehlerDifferential MvPolynomial

universe u

section

variable {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor {p : ℕ} {K : Type*} [Field K] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (r : S' →+* K) (i : Fin n) : S' :=
  ∏ k, if r (C'.coord k) = 0 then 1 else C'.coord k ^ Φ.a i k

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.coordinate_image_eq_mul_unit {p : ℕ} {K : Type*} [Field K] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (r : S' →+* K)
    (i : Fin n) (hi : i ∈ C.xs) (l : Fin n') (hl : r (C'.coord l) = 0) (h1 : Φ.a i l = 1)
    (h0 : ∀ l', l' ≠ l → r (C'.coord l') = 0 → Φ.a i l' = 0) :
    Φ.Φ (C.coord i) = C'.coord l * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor Φ r i * Φ.u i) := by
  rw [Φ.hx i hi, ← mul_assoc]
  congr 1
  have hsplit : ∀ k, C'.coord k ^ Φ.a i k = (if k = l then C'.coord k else 1) *
      (if r (C'.coord k) = 0 then 1 else C'.coord k ^ Φ.a i k) := by
    intro k
    by_cases hk : k = l
    · subst hk; simp [hl, h1]
    · by_cases hr : r (C'.coord k) = 0
      · simp [hk, hr, h0 k hk hr]
      · simp [hk, hr]
  rw [Finset.prod_congr rfl fun k _ => hsplit k, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.isUnit_unitFactor_mul {p : ℕ} {K : Type*} [Field K] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (r : S' →+* K) {L' : Type u} [CommRing L'] [Algebra S' L']
    (hu : ∀ k, r (C'.coord k) ≠ 0 → IsUnit (algebraMap S' L' (C'.coord k))) (i : Fin n) :
    IsUnit (algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor Φ r i * Φ.u i)) := by
  classical
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor, map_prod]
  refine IsUnit.mul (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun k _ => ?_)
    ((Φ.u_unit i).map _)
  split_ifs with hk
  · simp
  · rw [map_pow]; exact (hu k hk).pow _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.UnitFactors

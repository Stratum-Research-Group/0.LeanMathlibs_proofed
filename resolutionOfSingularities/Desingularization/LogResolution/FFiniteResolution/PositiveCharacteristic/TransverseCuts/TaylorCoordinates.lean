import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DerivationOfExpansion
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def allCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Fin (C.r + C.c + C.d) → K :=
  Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W

def freeChartIndex {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    Fin (C.r + C.c + C.d) → (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) :=
  Fin.append (fun j => Sum.inr (Sum.inl j)) (fun l => Sum.inr (Sum.inr l))

theorem freeChartIndex_injective {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    Function.Injective (freeChartIndex C) := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [freeChartIndex, Fin.append_left, Sum.inr.injEq, Sum.inl.injEq] at h
      rw [h]
    | right b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
  | right a =>
    induction b using Fin.addCases with
    | left b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
    | right b =>
      simp only [freeChartIndex, Fin.append_right, Sum.inr.injEq] at h
      rw [h]

theorem allCoords_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) (m) :
    allCoords C m ∈ R := by
  induction m using Fin.addCases with
  | left j =>
    rw [allCoords, Fin.append_left]
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (baseUnits_mem_nonUnitsIn C hC i).1
    | right l =>
      rw [Fin.append_right]
      exact (freeParams_mem_nonUnitsIn C l).1
  | right l =>
    rw [allCoords, Fin.append_right]
    exact residueBasisLift_mem C l

theorem isTaylorMap_apply_allCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K)
    (hT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsTaylorMap (k := k) (toFreeCoord C hC).e (toFreeCoord C hC).y (toFreeCoord C hC).W 1 τ) (m) :
    τ (allCoords C m) = MvPowerSeries.C (allCoords C m) + X (freeChartIndex C m) := by
  obtain ⟨-, -, hy, hW⟩ := hT
  induction m using Fin.addCases with
  | left j =>
    have h1 := hy j
    simp only [map_one, one_mul] at h1
    simp only [allCoords, freeChartIndex, Fin.append_left]
    exact h1
  | right l =>
    have h1 := hW l
    simp only [map_one, one_mul] at h1
    simp only [allCoords, freeChartIndex, Fin.append_right]
    exact h1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

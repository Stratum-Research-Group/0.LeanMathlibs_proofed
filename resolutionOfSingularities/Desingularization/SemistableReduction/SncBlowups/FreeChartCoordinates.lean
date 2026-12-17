import Desingularization.SemistableReduction.SncBlowups.EtaleDerivation
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def coordinates {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) : Fin (C.r + C.c + C.d) → K :=
  Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W

def freeChartIndex {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) :
    Fin (C.r + C.c + C.d) → (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) :=
  Fin.append (fun j => Sum.inr (Sum.inl j)) (fun l => Sum.inr (Sum.inr l))

theorem idx_injective {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) : Function.Injective (freeChartIndex C) := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp only [freeChartIndex, Fin.append_left, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
    | right b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
  | right a =>
    induction b using Fin.addCases with
    | left b => simp [freeChartIndex, Fin.append_left, Fin.append_right] at h
    | right b => simp only [freeChartIndex, Fin.append_right, Sum.inr.injEq] at h; rw [h]

theorem tOf_mem {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) (m) : coordinates C m ∈ R := by
  induction m using Fin.addCases with
  | left j =>
    rw [coordinates, Fin.append_left]
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (e_mem_nonunits C hC i).1
    | right l => rw [Fin.append_right]; exact (y_mem_nonunits C l).1
  | right l => rw [coordinates, Fin.append_right]; exact W_mem C l

theorem taylor_tOf_eq {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C)
    (τ : K →ₐ[k] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K)
    (hT : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsTaylorMap (k := k) (forgetBoundary C hC).e (forgetBoundary C hC).y (forgetBoundary C hC).W 1 τ) (m) :
    τ (coordinates C m) = MvPowerSeries.C (coordinates C m) + X (freeChartIndex C m) := by
  obtain ⟨-, -, hy, hW⟩ := hT
  induction m using Fin.addCases with
  | left j =>
    have := hy j
    simp only [map_one, one_mul] at this
    simp only [coordinates, freeChartIndex, Fin.append_left]
    exact this
  | right l =>
    have := hW l
    simp only [map_one, one_mul] at this
    simp only [coordinates, freeChartIndex, Fin.append_right]
    exact this

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties

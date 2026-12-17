import LargeCharacteristic.Stage.Basic

noncomputable section

namespace LargeCharacteristic.Mixed

variable {A : Type*} [CommRing A] {r : ℕ}

def firstStageChart (T : Finset (Fin r)) (z : Fin r → A) : Subalgebra A (Laurent A r) :=
  Algebra.adjoin A (Set.range (fun j => (Laurent.tau j : Laurent A r)) ∪
    Set.range (fun j => (Laurent.monomial (Pi.single j (-2)) (z j) : Laurent A r)) ∪
    (fun i => (Laurent.monomial (-(Pi.single i 1 : Fin r → ℤ)) 1 : Laurent A r)) '' ((T : Set (Fin r))ᶜ))

def firstStageChartTau (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) : firstStageChart T z :=
  ⟨Laurent.tau j, Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, rfl⟩))⟩

def firstStageChartV (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) : firstStageChart T z :=
  ⟨Laurent.monomial (Pi.single j (-2)) (z j), Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))⟩

end LargeCharacteristic.Mixed

end

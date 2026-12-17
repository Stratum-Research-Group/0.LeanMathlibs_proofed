import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MaximalIdealSquare
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

namespace MaximalIdealSquare

theorem ne_zero_of_linearIndependent_mod_maximalIdeal_sq {R : Type*} [CommRing R] [IsLocalRing R] {c : ℕ} (g : Fin c → R)
    (hg : ∀ l : Fin c → R, ∑ k, l k * g k ∈ IsLocalRing.maximalIdeal R ^ 2 → ∀ k, l k ∈ IsLocalRing.maximalIdeal R)
    (i : Fin c) : g i ≠ 0 := fun h0 => by
  have := hg (Pi.single i 1) (by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (by simp), h0, mul_zero]
    exact Ideal.zero_mem _) i
  rw [Pi.single_eq_same] at this
  exact (IsLocalRing.mem_maximalIdeal _).1 this isUnit_one

end MaximalIdealSquare

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

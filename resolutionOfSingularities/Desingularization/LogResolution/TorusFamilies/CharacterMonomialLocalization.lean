import Desingularization.LogResolution.TorusFamilies.CharacterMonomial
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')
theorem characterMonomial_eq_laurentMonomial (a : Fin r → ℤ) : characterMonomial e y ν (a, 0, 0) = LogCharts.laurentMonomial e a := by simp [characterMonomial]
theorem characterMonomial_single (j : Fin c) : characterMonomial e y ν (0, Pi.single j 1, 0) = y j := by
  simp only [characterMonomial, laurentMonomial_zero, one_mul, zpow_zero, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
theorem characterMonomial_nu (n : ℤ) : characterMonomial e y ν (0, 0, n) = ν ^ n := by simp [characterMonomial, laurentMonomial_zero]
end

variable {E : Subalgebra k K'} (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {p : Ideal E} (hp : p.IsPrime) (hE : Desingularization.LogRegularModels.IsAffineChart E)

include hp hE in
theorem isPoint_localizationMaxHomogeneousSubideal : IsPoint (localizationMaxHomogeneousSubideal ht hinv p) := ⟨E, hE, localizationMaxHomogeneousSubideal_mem_spec ht hinv hp⟩

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

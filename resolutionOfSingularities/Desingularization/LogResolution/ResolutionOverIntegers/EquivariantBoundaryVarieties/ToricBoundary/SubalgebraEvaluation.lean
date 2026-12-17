import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ResidueFieldSeparatingBasis
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_mem_of_closure_eq {B : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}
    (G : Set (Fin r → ℤ)) (hG : AddSubmonoid.closure G = Q) (h : ∀ g ∈ G, unitMonomial e g ∈ B) :
    ∀ q ∈ Q, unitMonomial e q ∈ B := by
  intro q hq
  rw [← hG] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => simp [unitMonomial]
  | add x y _ _ hx hy => rw [unitMonomial_add]; exact B.mul_mem hx hy

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary

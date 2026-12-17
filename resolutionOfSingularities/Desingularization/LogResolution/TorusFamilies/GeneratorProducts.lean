import Desingularization.LogResolution.TorusFamilies.ExtendedMonoidSums
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (Gs : Finset (ExponentLattice r c))

noncomputable def generatorProd (α : Gs → ℕ) : K' := ∏ x : Gs, characterMonomial e y ν x ^ α x

def generatorProdWeight (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : ℤ := ∑ x : Gs, (α x : ℤ) * wt x

theorem generatorProd_add (α β : Gs → ℕ) : generatorProd e y ν Gs (α + β) = generatorProd e y ν Gs α * generatorProd e y ν Gs β := by
  simp [generatorProd, pow_add, Finset.prod_mul_distrib]

theorem generatorProd_zero : generatorProd e y ν Gs 0 = 1 := by simp [generatorProd]

theorem generatorProd_single (x : Gs) (m : ℕ) : generatorProd e y ν Gs (Pi.single x m) = characterMonomial e y ν x ^ m := by
  classical
  unfold generatorProd
  rw [Finset.prod_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProdWeight_add (wt : ExponentLattice r c →+ ℤ) (α β : Gs → ℕ) : generatorProdWeight Gs wt (α + β) = generatorProdWeight Gs wt α + generatorProdWeight Gs wt β := by
  simp [generatorProdWeight, add_mul, Finset.sum_add_distrib]

theorem generatorProdWeight_zero (wt : ExponentLattice r c →+ ℤ) : generatorProdWeight Gs wt 0 = 0 := by simp [generatorProdWeight]

theorem generatorProdWeight_single (wt : ExponentLattice r c →+ ℤ) (x : Gs) (m : ℕ) : generatorProdWeight Gs wt (Pi.single x m) = m * wt x := by
  classical
  unfold generatorProdWeight
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProd_eq_characterMonomial_sum (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0) (α : Gs → ℕ) :
    generatorProd e y ν Gs α = characterMonomial e y ν (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  rw [characterMonomial_sum e y ν hy0 hν0, generatorProd]
  exact Finset.prod_congr rfl fun x _ => (characterMonomial_nsmul e y ν hy0 hν0 _ _).symm

theorem generatorProdWeight_eq_weight_sum (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : generatorProdWeight Gs wt α = wt (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  unfold generatorProdWeight; rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
end

variable (i μ) in
def generatorPowerSpan {r c : ℕ} (R' : Subalgebra k K') (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (wt : ExponentLattice r c →+ ℤ)
    (Gs : Finset (ExponentLattice r c)) (n : ℕ) (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {z | ∃ α : Gs → ℕ, n ≤ ∑ x, α x ∧
    ∃ b ∈ weightSpace i μ R' (l - generatorProdWeight Gs wt α), z = generatorProd e y ν Gs α * b}

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

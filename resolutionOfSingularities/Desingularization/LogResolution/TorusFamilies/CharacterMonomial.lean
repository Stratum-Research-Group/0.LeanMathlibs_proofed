import Desingularization.LogResolution.TorusFamilies.NonUnitsApproximation
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

noncomputable def characterMonomial {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (x : ExponentLattice r c) : K' :=
  LogCharts.laurentMonomial e x.1 * (∏ j, y j ^ x.2.1 j) * ν ^ x.2.2

def linearWeight {r c : ℕ} (we : Fin r → ℤ) (wy : Fin c → ℤ) (lam : ℤ) : ExponentLattice r c →+ ℤ where
  toFun x := ∑ j, x.1 j * we j + ∑ j, x.2.1 j * wy j + x.2.2 * lam
  map_zero' := by simp
  map_add' x x' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem linearWeight_apply {r c : ℕ} (we : Fin r → ℤ) (wy : Fin c → ℤ) (lam : ℤ) (x : ExponentLattice r c) :
    linearWeight we wy lam x = ∑ j, x.1 j * we j + ∑ j, x.2.1 j * wy j + x.2.2 * lam := rfl

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')

theorem characterMonomial_zero : characterMonomial e y ν 0 = 1 := by simp [characterMonomial, laurentMonomial_zero]

theorem characterMonomial_add (hy : ∀ j, y j ≠ 0) (hν : ν ≠ 0) (x x' : ExponentLattice r c) :
    characterMonomial e y ν (x + x') = characterMonomial e y ν x * characterMonomial e y ν x' := by
  simp only [characterMonomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, laurentMonomial_add]
  rw [zpow_add₀ hν]
  have h : ∏ j, y j ^ (x.2.1 j + x'.2.1 j) = (∏ j, y j ^ x.2.1 j) * ∏ j, y j ^ x'.2.1 j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hy j) _ _
  rw [h]
  ring

theorem laurentMonomial_eq_prod (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ j, (e j : K') ^ a j := by
  simp [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem hasPowerWeight_characterMonomial (hμ : μ ≠ 0) {we : Fin r → ℤ} {wy : Fin c → ℤ} {lam : ℤ}
    (hwe : ∀ j, HasPowerWeight i μ (we j) (e j : K')) (hwy : ∀ j, HasPowerWeight i μ (wy j) (y j)) (hνw : HasPowerWeight i μ lam ν)
    (x : ExponentLattice r c) : HasPowerWeight i μ (linearWeight we wy lam x) (characterMonomial e y ν x) := by
  rw [linearWeight_apply, characterMonomial, laurentMonomial_eq_prod]
  refine hasPowerWeight_mul i hμ (hasPowerWeight_mul i hμ ?_ ?_) ?_
  · exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) _
  · exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwy j) _
  · exact hasPowerWeight_zpow i hμ hνw _
end

theorem add_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x x' : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c)
    (hx' : x' ∈ extendedMonoid Q c) : x + x' ∈ extendedMonoid Q c :=
  ⟨Q.add_mem hx.1 hx'.1, fun j => by
    have h1 := hx.2 j
    have h2 := hx'.2 j
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    omega⟩

theorem zero_mem_extendedMonoid {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : (0 : ExponentLattice r c) ∈ extendedMonoid Q c :=
  ⟨Q.zero_mem, fun _ => le_refl _⟩

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

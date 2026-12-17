import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitApproximation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

noncomputable def laurentCharacter {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (x : ExponentLattice r c) : K' :=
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

theorem laurentCharacter_zero : laurentCharacter e y ν 0 = 1 := by simp [laurentCharacter, laurentMonomial_zero]

theorem laurentCharacter_add (hy : ∀ j, y j ≠ 0) (hν : ν ≠ 0) (x x' : ExponentLattice r c) :
    laurentCharacter e y ν (x + x') = laurentCharacter e y ν x * laurentCharacter e y ν x' := by
  simp only [laurentCharacter, Prod.fst_add, Prod.snd_add, Pi.add_apply, laurentMonomial_add]
  rw [zpow_add₀ hν]
  have h : ∏ j, y j ^ (x.2.1 j + x'.2.1 j) = (∏ j, y j ^ x.2.1 j) * ∏ j, y j ^ x'.2.1 j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hy j) _ _
  rw [h]; ring

theorem laurentMonomial_eq_prod_zpow (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ j, (e j : K') ^ a j := by
  simp [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem hasWeight_laurentCharacter (hμ : μ ≠ 0) {we : Fin r → ℤ} {wy : Fin c → ℤ} {lam : ℤ}
    (hwe : ∀ j, HasWeight i μ (we j) (e j : K')) (hwy : ∀ j, HasWeight i μ (wy j) (y j)) (hνw : HasWeight i μ lam ν)
    (x : ExponentLattice r c) : HasWeight i μ (linearWeight we wy lam x) (laurentCharacter e y ν x) := by
  rw [linearWeight_apply, laurentCharacter, laurentMonomial_eq_prod_zpow]
  refine hasWeight_mul i hμ (hasWeight_mul i hμ ?_ ?_) ?_
  · exact hasWeight_prod i hμ _ _ _ fun j _ => hasWeight_zpow i hμ (hwe j) _
  · exact hasWeight_prod i hμ _ _ _ fun j _ => hasWeight_zpow i hμ (hwy j) _
  · exact hasWeight_zpow i hμ hνw _
end

theorem mul_add_mem_extendedExponentMonoid {vk : Valuation k NNReal} {r c m : ℕ} {t : Fin m → Fin r → kˣ} {x x' : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c)
    (hx' : x' ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c) : ((x.1 * x'.1, x.2 + x'.2) : k × ExponentLattice r c) ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c :=
  ⟨mul_ne_zero hx.1 hx'.1, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid (q := (x.1, x.2.1)) (q' := (x'.1, x'.2.1)) hx.2.1 hx'.2.1,
    fun j => by have := hx.2.2 j; have := hx'.2.2 j; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; omega⟩

theorem one_zero_mem_extendedExponentMonoid {vk : Valuation k NNReal} {r m : ℕ} (c : ℕ) (t : Fin m → Fin r → kˣ) : ((1 : k), (0 : ExponentLattice r c)) ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c :=
  ⟨one_ne_zero, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, fun _ => le_refl _⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates

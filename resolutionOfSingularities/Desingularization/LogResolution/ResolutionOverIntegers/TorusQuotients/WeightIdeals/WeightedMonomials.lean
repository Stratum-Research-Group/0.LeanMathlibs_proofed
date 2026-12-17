import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightArithmetic
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

theorem zpow_mem_of_nonneg {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {x : K}
    (hx : x ∈ A) {n : ℤ} (hn : 0 ≤ n) : x ^ n ∈ A := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  simpa using A.pow_mem hx m

theorem zpow_mem_of_isUnitIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {x : K}
    (hx : IsUnitIn A x) (n : ℤ) : x ^ n ∈ A := by
  cases n with
  | ofNat m => simpa using A.pow_mem hx.1 m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact A.pow_mem hx.2.2 _

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousCoordinates p T E r f)

def weight : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc →+ ℤ where
  toFun m := (∑ i, m.1 i * H.dx i) + (∑ j, m.2.1 j * H.yWeight j) + m.2.2 * H.w
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem weight_apply (m : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) :
    weight H m = (∑ i, m.1 i * H.dx i) + (∑ j, m.2.1 j * H.yWeight j) + m.2.2 * H.w := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators

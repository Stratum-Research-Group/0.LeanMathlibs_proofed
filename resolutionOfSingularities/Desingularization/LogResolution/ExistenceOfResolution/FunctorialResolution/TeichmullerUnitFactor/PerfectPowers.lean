import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PerfectPowers
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.pow_ne_zero_of_perfect {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {a : O}
    (ha : a ≠ 0) (d : ℕ) : a ^ d ≠ 0 := by
  intro h0
  apply ha
  have hk : d ≤ p ^ d := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h1 : a ^ p ^ d = 0 := by rw [← Nat.sub_add_cancel hk, pow_add, h0, mul_zero]
  have hinj : Function.Injective (frobenius O p)^[d] :=
    (PerfectRing.bijective_frobenius (R := O) (p := p)).1.iterate d
  apply hinj
  rw [iterate_frobenius, h1, iterate_frobenius, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PerfectPowers

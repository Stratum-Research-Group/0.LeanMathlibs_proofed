import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem monomialIdeal_eq_bot_of_forall_not_mem {k : Type u} [CommRing k] {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} (T : Type u) [CommRing T]
    [Algebra (AddMonoidAlgebra k Q) T] (E : Set (Fin n → ℤ)) (hE : ∀ a, a ∉ E) : monomialIdeal k Q T E = ⊥ := by
  unfold monomialIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨q, hq, -⟩
  exact absurd hq (hE _)

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q')

noncomputable instance instAlgebraAddMonoidAlgebraBaseChangeChartRing : Algebra (AddMonoidAlgebra k Q') (baseChangeChartRing T hQ) :=
  ((algebraMap (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ)).comp MvPolynomial.C).toAlgebra

instance instIsScalarTowerAddMonoidAlgebraBaseChangeChartRing : IsScalarTower (AddMonoidAlgebra k Q') (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem monomial_baseChangeChartRing (q : Q') : monomial k Q' (baseChangeChartRing T hQ) q = algebraMap (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) (toricMonomial k Q' T.c q) := rfl

theorem const_baseChangeChartRing (a : k) : const k Q' (baseChangeChartRing T hQ) a = algebraMap (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) (toricConst k Q' T.c a) := rfl

def colonIdeal {R : Type u} [CommRing R] (I : Ideal R) (y : R) : Ideal R where
  carrier := {a | a * y ∈ I}
  add_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq] at *; rw [add_mul]; exact I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by simp only [Set.mem_setOf_eq, smul_eq_mul] at *; rw [mul_assoc]; exact I.mul_mem_left c ha

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

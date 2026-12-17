import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquationSupplement
open scoped BigOperators TensorProduct
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_add {k : Type u} [CommRing k] {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} (T : Type u) [CommRing T]
    [Algebra (AddMonoidAlgebra k Q) T] (a b : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T b := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_nsmul {k : Type u} [CommRing k] {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} (T : Type u) [CommRing T]
    [Algebra (AddMonoidAlgebra k Q) T] (m : ℕ) (a : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T (m • a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T a ^ m := by
  induction m with
  | zero =>
    simp only [zero_smul, pow_zero]
    show algebraMap _ T (AddMonoidAlgebra.single 0 1) = 1
    rw [← AddMonoidAlgebra.one_def, map_one]
  | succ m ih => rw [succ_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_add, ih, pow_succ]

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.const_natCast (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (m : k) = (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.const_baseChangeChartRing]
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q' T.c (m : k) = (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst
    rw [← AddMonoidAlgebra.natCast_def, map_natCast]
  rw [h, map_natCast]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ ((p : T.S) - T.G)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ = (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) - _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ T.G := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation, map_sub, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_mem_of_isInterior (z : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ)) [z.IsPrime] {α' : Q'} (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) α' ∈ z)
    {q : Q'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (q : Fin (r + l) → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) q ∈ z := by
  obtain ⟨n, hn⟩ := hq.2 α' α'.2
  have e1 : n • q = α' + ⟨_, hn⟩ := by
    apply Subtype.ext
    simp
  have hpow : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) q ^ n ∈ z := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_nsmul, e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_add]
    exact z.mul_mem_right _ hz
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance n hpow

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquationSupplement

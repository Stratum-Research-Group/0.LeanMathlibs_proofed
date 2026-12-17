import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansionSupplement
open scoped BigOperators TensorProduct
section
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q') (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorMonomial : T.S := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q T.c ⟨α, T.αint.1⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_eq_interiorMonomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ⟨_, hα'.1⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorMonomial T) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorMonomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroPolyHom_toricMonomial]; rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) : Prop := ∃ N : ℕ, ∃ D : Finset (Fin l → ℤ), ∃ s : (Fin l → ℤ) → T.S,
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ⟨_, hα'.1⟩ ^ N * x = ∑ d ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorShift hQ'T hα' d) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ (s d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' 0 := ⟨0, ∅, fun _ => 0, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_mul_toBaseChangeChartRing {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ} (b : T.S) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' (x * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ b) := by
  obtain ⟨N, D, s, h⟩ := hx
  refine ⟨N, D, fun d => s d * b, ?_⟩
  rw [← mul_assoc, h]
  simp only [Finset.sum_mul, map_mul, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_add {x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' (x + y) := by
  classical
  obtain ⟨N, D, s, h1⟩ := hx
  obtain ⟨M, E, s', h2⟩ := hy
  refine ⟨N + M, D ∪ E, fun d => (if d ∈ D then _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorMonomial T ^ M * s d else 0) + (if d ∈ E then _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorMonomial T ^ N * s' d else 0), ?_⟩
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ⟨_, hα'.1⟩ with hc
  have e1 : c ^ (N + M) * (x + y) = c ^ M * (c ^ N * x) + c ^ N * (c ^ M * y) := by ring
  rw [e1, h1, h2]
  simp only [Finset.mul_sum]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.sum_union_ite_mem_left D E, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.sum_union_ite_mem_right D E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_add, mul_add]
  congr 1
  · split_ifs
    · rw [map_mul, map_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_eq_interiorMonomial T hQ hα', ← hc]; ring
    · simp
  · split_ifs
    · rw [map_mul, map_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_eq_interiorMonomial T hQ hα', ← hc]; ring
    · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_monomial (q : Q') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) q) := by
  set a0 : Fin r → ℤ := fun i => (q : Fin (r + l) → ℤ) (Fin.castAdd l i) with ha0
  set d : Fin l → ℤ := fun j => (q : Fin (r + l) → ℤ) (Fin.natAdd r j) with hd
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_add_nsmul_mem_of_isInterior T.toric T.αint (a0 - _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorShiftMultiplicity hQ'T hα' d • α)
  refine ⟨M, {d}, fun _ => algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q T.c ⟨_, hM⟩), ?_⟩
  rw [Finset.sum_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroPolyHom_toricMonomial, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_baseChangeChartRing, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_nsmul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_add, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_add]
  congr 1
  apply Subtype.ext
  have hq : (q : Fin (r + l) → ℤ) = Fin.append a0 d := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.append_castAdd_natAdd _).symm
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_appendZeroSubmonoidHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_interiorShift]
  rw [hq]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp; ring
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_algebraMap (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) m) := by
  induction m using MvPolynomial.induction_on with
  | C a =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_zero T hQ hQ'T hα'
    | add a b ha hb => rw [RingHom.map_add, RingHom.map_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_add T hQ hQ'T hα' ha hb
    | single q b =>
      have e1 : (MvPolynomial.C (AddMonoidAlgebra.single q b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q' T.c q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q' T.c b := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      rw [e1, map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroPolyHom_toricConst k hQ T.c b, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_algebraMap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_baseChangeChartRing]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_mul_toBaseChangeChartRing T hQ hQ'T hα' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_monomial T hQ hQ'T hα' q)
  | add f g hf hg => rw [RingHom.map_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_add T hQ hQ'T hα' hf hg
  | mul_X f i hf =>
    rw [map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroPolyHom_X k hQ T.c i, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_algebraMap]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_mul_toBaseChangeChartRing T hQ hQ'T hα' _ hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.HasInteriorShiftExpansion T hQ hQ'T hα' x := by
  induction x using _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing_induction T hQ with
  | h0 => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_zero T hQ hQ'T hα'
  | hm m s => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_mul_toBaseChangeChartRing T hQ hQ'T hα' s (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_algebraMap T hQ hQ'T hα' m)
  | hadd x y hx hy => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion_add T hQ hQ'T hα' hx hy

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansionSupplement

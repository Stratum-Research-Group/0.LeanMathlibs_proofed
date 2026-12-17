import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.MonomialMultiples
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImageSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.Specialization
open scoped BigOperators TensorProduct
section
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (t : Fin l → K'ˣ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.specialization_baseChangeEquation : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) = 0 := by
  have hmem : ((p : T.S) - T.G) ∈ RingHom.ker T.σ := by
    rw [T.ker]
    exact Ideal.subset_span rfl
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toBaseChangeChartRing, RingHom.mem_ker.mp hmem, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_span_of_monomial_pow_mul_mem (hk : IsDomain k) (hn : IsNoetherianRing k) (hp0 : (p : k) ≠ 0) (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p)
    (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q') (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k) (N : ℕ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ⟨_, hα'.1⟩ ^ N * x ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ}) : x ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ} := by
  induction N generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_span_of_monomial_mul_mem T hQ hk hn hp0 hpm hQ'T hα' hE
    rw [← mul_assoc, ← pow_succ']
    exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.specialization_monomial (q : Q') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) (q : Fin (r + l) → ℤ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_baseChangeChartRing]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toricMonomial T hQ t q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ker_specialization_eq_span (hk : IsDomain k) (hn : IsNoetherianRing k) (hp0 : (p : k) ≠ 0) (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p)
    (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q') (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k) (hLI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentMonomialsLinearIndependent.{u})
    (ht : AlgebraicIndependent K (fun i => (t i : K'))) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t) = Ideal.span {(p : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) - _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ T.G} := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation_eq]
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨N, D, s, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.hasInteriorShiftExpansion T hQ hQ'T hα' x
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_span_of_monomial_pow_mul_mem T hQ hk hn hp0 hpm hQ'T hα' hE N x
    rw [h]
    have hsum : ∑ d ∈ D, algebraMap K K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.interiorShiftMultiplicity hQ'T hα' d • α) * T.σ (s d)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial t d = 0 := by
      have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t) h
      rw [map_mul, hx, mul_zero, map_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.specialization_monomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toBaseChangeChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_interiorShift, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_append, map_mul]
      ring
    have hz := hLI K K' t ht D _ hsum
    refine Ideal.sum_mem _ (fun d hd => Ideal.mul_mem_left _ _ ?_)
    have h3 : T.σ (s d) = 0 := by
      rcases mul_eq_zero.mp (hz d hd) with h4 | h4
      · exact absurd h4 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero e _)
      · exact h4
    have h5 : s d ∈ Ideal.span {(p : T.S) - T.G} := by
      rw [← T.ker]
      exact h3
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h5
    rw [← ha, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]
    rintro _ rfl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.specialization_baseChangeEquation T hQ t

end
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.Specialization

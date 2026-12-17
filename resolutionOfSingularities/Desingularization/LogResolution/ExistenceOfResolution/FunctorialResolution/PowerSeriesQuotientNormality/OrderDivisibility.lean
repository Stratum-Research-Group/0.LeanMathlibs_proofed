import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.ApproximateQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderDivisibility
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ} {F : MvPowerSeries (Fin n) A}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_mul [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) [IsDomain (A ⧸ Ideal.span {ξ})]
    {s u : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}} {d : ℕ} {S : MvPowerSeries (Fin n) A}
    (hS : Ideal.Quotient.mk _ S = s) (hSo : (d : ℕ∞) ≤ S.order) (hSi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ d S ≠ 0) {N : ℕ}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F N (s * u)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (N - d) u := by
  by_cases hu : u = 0
  · rw [hu]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero _
  obtain ⟨e', U, hU, hUo, hUi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hu
  have hN : N ≤ d + e' := by
    by_contra hlt
    have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (d + e') (S * U) ≠ 0 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ hSo hUo]; exact mul_ne_zero hSi hUi
    apply hi
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ (le_trans (by rw [Nat.cast_add]; exact add_le_add hSo hUo) le_order_mul), map_mul, hS, hU]
    exact h.mono (by omega)
  exact ⟨U, hU, le_trans (by exact_mod_cast (by omega : N - d ≤ e')) hUo⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_eq_mul_of_forall_hasOrderAtLeast [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) [IsDomain (A ⧸ Ideal.span {ξ})]
    {a s : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}} (hs : s ≠ 0) (h : ∀ N : ℕ, ∃ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F N (a - s * t)) :
    ∃ t, a = s * t := by
  choose t ht using h
  obtain ⟨d, S, hS, hSo, hSi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hs
  have hu : ∀ M : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F M (t (M + 1 + d) - t (M + d)) := by
    intro M
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (M + d) (s * (t (M + 1 + d) - t (M + d))) := by
      have e : s * (t (M + 1 + d) - t (M + d)) = (a - s * t (M + d)) - (a - s * t (M + 1 + d)) := by ring
      rw [e]
      exact (ht _).sub ((ht _).mono (by omega))
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_mul hF hξ hS hSo hSi h1
    rwa [Nat.add_sub_cancel] at this
  choose D hD hDo using hu
  obtain ⟨U0, hU0⟩ := Ideal.Quotient.mk_surjective (t (0 + d))
  have hUmk : ∀ M : ℕ, Ideal.Quotient.mk (Ideal.span {F}) (U0 + ∑ i ∈ Finset.range M, D i) = t (M + d) := by
    intro M
    induction M with
    | zero => simpa using hU0
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, map_add, ih, hD]
      ring
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_limit_of_cauchy (fun M => U0 + ∑ i ∈ Finset.range M, D i) (fun M => by
    have e : (U0 + ∑ i ∈ Finset.range (M + 1), D i) - (U0 + ∑ i ∈ Finset.range M, D i) = D M := by
      rw [Finset.sum_range_succ]; ring
    show (M : ℕ∞) ≤ ((U0 + ∑ i ∈ Finset.range (M + 1), D i) - (U0 + ∑ i ∈ Finset.range M, D i)).order
    rw [e]
    exact hDo M)
  refine ⟨Ideal.Quotient.mk _ g, ?_⟩
  rw [← sub_eq_zero]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.eq_zero_of_forall_hasOrderAtLeast (by rw [hF]; exact hξ) fun M => ?_
  have e : a - s * Ideal.Quotient.mk _ g = (a - s * t (M + d)) -
      s * Ideal.Quotient.mk (Ideal.span {F}) (g - (U0 + ∑ i ∈ Finset.range M, D i)) := by
    rw [map_sub, hUmk]; ring
  rw [e]
  exact ((ht _).mono (by omega)).sub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast.mul_left _ ⟨_, rfl, hg M⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderDivisibility

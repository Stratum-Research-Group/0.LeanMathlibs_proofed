import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {m : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.monomialInverted_eq_piInverted : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R c m := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.pow_mul_monomialPower (hc : c ≠ 0) (M : ℕ) : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c m (-(M : ℤ)) = 1 := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, add_neg_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.mul_monomialPower_mem (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) (N : ℕ) :
    x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c m (-(N : ℤ)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff hc hs).2 ⟨x, hx, N, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) :
    ∃ N : ℕ, ∀ M, N ≤ M → y * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M ∈ R := by
  obtain ⟨x, hx, N, hN⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff hc hs).1 hy
  refine ⟨N, fun M hM => ?_⟩
  rw [hN, mul_assoc, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
  have e : -(N : ℤ) + (M : ℤ) = ((M - N : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hM]; ring
  rw [e]
  exact R.mul_mem hx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_mem hc hs _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.homogeneous_mul_pow {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {n : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x n) (M : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M) (n + (M : ℤ) • m) := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower c m _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddAt_mul_even_pow {D : Fin r} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D x) (M : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (x * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * M)) := by
  obtain ⟨n, hn1, hn2⟩ := hx
  refine ⟨n + ((2 * M : ℕ) : ℤ) • m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.homogeneous_mul_pow hn1 _, ?_⟩
  have e : (n + ((2 * M : ℕ) : ℤ) • m) D = n D + 2 * ((M : ℤ) * m D) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [e]
  exact hn2.add_even (even_two_mul _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.mul_mem_of_mem_span {A B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAB : A ≤ B) (S : Set A) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hS : ∀ g ∈ S, h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B) (g : A) (hg : g ∈ Ideal.span S) : h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [ZeroMemClass.coe_zero, mul_zero]; exact B.zero_mem
  | add x y _ _ hx hy => rw [Subalgebra.coe_add, mul_add]; exact B.add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
    exact B.mul_mem (hAB a.2) hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono {A B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAB : A ≤ B) {D : Fin r} {g : A} (hg : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D A) :
    (⟨g, hAB g.2⟩ : B) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D B := hg

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers

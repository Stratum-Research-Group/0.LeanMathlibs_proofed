import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {m : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {D : Fin r} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m)) :
    ∃ N : ℕ, ∃ h : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R := by
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hs x.2
  refine h.elim fun N hN => ⟨N, hN _ (by omega), ?_⟩
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddAt_mul_even_pow (m := m) (c := c) hx N

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend_to_oddIdeal (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m), ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y := by
  intro x hx
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend hc hs hx
  refine h.elim fun N hN => hN.elim fun hm ho => ⟨2 * N, ⟨_, hm⟩, Ideal.subset_span ho, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_le_comap (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m)).comap
      (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (R := R) (c := c) (m := m))).toRingHom := by
  refine Ideal.span_le.2 fun x hx => ?_
  refine hx.elim fun f hf => hf.2.elim fun h hh => ?_
  refine Ideal.subset_span ⟨⟨f, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted f.2⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hf.1, h, fun g hg => ?_, hh.2⟩
  have hd := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend hc hs hg
  refine hd.elim fun N hN => hN.elim fun hm ho => ?_
  have h1 := hh.1 _ ho
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.mul_monomialPower_mem hc hs h1 (2 * N)
  have e : h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c m (-((2 * N : ℕ) : ℤ)) = h * g := by
    rw [mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.pow_mul_monomialPower hc, mul_one]
  rw [← e]
  simpa only [mul_assoc] using h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_ascends (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) :
    ∀ y : R, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∃ h : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m,
      (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) :=
  fun y hy => ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted y.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_le_comap hc hs D hy⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent

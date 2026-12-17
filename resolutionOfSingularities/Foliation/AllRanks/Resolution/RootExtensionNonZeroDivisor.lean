import Foliation.AllRanks.Resolution.RootExtensionBasic
import Foliation.AllRanks.Resolution.ChartRingGenerators

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

theorem eq_zero_of_adjoinRoot_of_mul_eq_zero {R : Type*} [CommRing R] (P : R[X]) (hP : P.Monic) (a : R)
    (ha : ∀ x : R, a * x = 0 → x = 0) : ∀ b : AdjoinRoot P, AdjoinRoot.of P a * b = 0 → b = 0 := by
  intro b hb
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  by_cases h1 : P = 1
  · rw [AdjoinRoot.mk_eq_zero, h1]
    exact one_dvd _
  have hq : AdjoinRoot.mk P p = AdjoinRoot.mk P (p %ₘ P) := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨p /ₘ P, ?_⟩
    have := modByMonic_add_div p P
    linear_combination this.symm
  rw [hq] at hb ⊢
  rw [AdjoinRoot.of, RingHom.comp_apply, ← _root_.map_mul, AdjoinRoot.mk_eq_zero] at hb
  have hdeg : (C a * (p %ₘ P)).natDegree < P.natDegree ∨ C a * (p %ₘ P) = 0 := by
    by_cases h0 : C a * (p %ₘ P) = 0
    · exact Or.inr h0
    · left
      calc (C a * (p %ₘ P)).natDegree ≤ (p %ₘ P).natDegree := natDegree_C_mul_le _ _
        _ < P.natDegree := natDegree_modByMonic_lt p hP h1
  have h0 : C a * (p %ₘ P) = 0 := by
    rcases hdeg with hlt | h0
    · by_contra hne
      exact hP.not_dvd_of_natDegree_lt hne hlt hb
    · exact h0
  have hz : p %ₘ P = 0 := by
    ext i
    have := congrArg (fun q => q.coeff i) h0
    simp only [coeff_C_mul, coeff_zero] at this
    simpa using ha _ this
  rw [hz, _root_.map_zero]

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (u : ci.chartRing)

theorem eq_zero_of_radicalInChart_mul_eq_zero : ∀ a : ci.chartRing, ci.radicalInChart * a = 0 → a = 0 := by
  intro a ha
  apply Subtype.ext
  have h := congrArg (fun z : ci.chartRing => (z : ci.AdjoinRadicalAway)) ha
  simp only [Subalgebra.coe_mul, Subalgebra.coe_zero] at h
  have h2 : ci.radicalInv * (ci.radical * (a : ci.AdjoinRadicalAway)) = 0 := by
    rw [show ci.radical = ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) from rfl, h, mul_zero]
  rw [← mul_assoc, radicalInv_mul_radical, one_mul] at h2
  simpa using h2

theorem eq_zero_of_radicalInChart_mul_eq_zero_chartAway : ∀ a : ci.ChartAway u, algebraMap ci.chartRing (ci.ChartAway u) ci.radicalInChart * a = 0 → a = 0 := by
  intro a ha
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) a
  rw [← IsLocalization.mk'_one (M := Submonoid.powers u) (ci.ChartAway u), ← IsLocalization.mk'_mul,
    one_mul, IsLocalization.mk'_eq_zero_iff] at ha
  obtain ⟨c, hc⟩ := ha
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨c, ?_⟩
  have : ci.radicalInChart * ((c : ci.chartRing) * x) = 0 := by rw [← hc]; ring
  exact eq_zero_of_radicalInChart_mul_eq_zero ci _ this

theorem eq_zero_of_unitRootAlgebraMap_radicalInChart_mul_eq_zero (h : 1 ≤ ci.denominator * ci.exponent) : ∀ b : ci.UnitRootAlgebra u, ci.unitRootAlgebraMap u ci.radicalInChart * b = 0 → b = 0 := by
  intro b hb
  refine eq_zero_of_adjoinRoot_of_mul_eq_zero (ci.unitRootPolynomial u) (unitRootPolynomial_monic ci u h) _ (eq_zero_of_radicalInChart_mul_eq_zero_chartAway ci u) b ?_
  rw [← AdjoinRoot.algebraMap_eq]
  exact hb

end Foliation.AllRanks.Resolution.RootExtension

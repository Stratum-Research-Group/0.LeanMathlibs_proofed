import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AlgebraicOverUniformizer
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk]

theorem valuation_aeval_le_one (g : ValuedGround kk) {w : g.Eb} (hw : g.vE w ≤ 1) (f : kk[X]) : g.vE (aeval w f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (g.vE.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]; exact mul_le_one' (g.valuation_algebraMap_le_one a) (pow_le_one' hw n)

theorem valuation_aeval_eq_one_of_coeff_zero_ne_zero (g : ValuedGround kk) {w : g.Eb} (hw : g.vE w < 1) {f : kk[X]} (hf : f.coeff 0 ≠ 0) : g.vE (aeval w f) = 1 := by
  have h1 : aeval w f = w * aeval w f.divX + algebraMap kk g.Eb (f.coeff 0) := by
    calc aeval w f = aeval w (f.divX * X + C (f.coeff 0)) := by rw [Polynomial.divX_mul_X_add]
      _ = _ := by rw [map_add, map_mul, aeval_X, aeval_C, mul_comm]
  have h2 : g.vE (w * aeval w f.divX) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_aeval_le_one g hw.le _)) hw
  rw [h1, Valuation.map_add_eq_of_lt_right _ (by rw [g.triv _ hf]; exact h2), g.triv _ hf]

theorem exists_eq_X_pow_mul_coeff_zero_ne_zero {f : kk[X]} (hf : f ≠ 0) : ∃ (n : ℕ) (q : kk[X]), f = X ^ n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  rw [C_0, sub_zero] at hq hd
  exact ⟨_, q, hq, fun h => hd (X_dvd_iff.2 h)⟩

theorem aeval_ne_zero_of_valuation_lt_one (g : ValuedGround kk) {w : g.Eb} (hw0 : w ≠ 0) (hw : g.vE w < 1) {f : kk[X]} (hf : f ≠ 0) : aeval w f ≠ 0 := by
  obtain ⟨n, q, rfl, hq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hf
  rw [map_mul, map_pow, aeval_X]
  refine mul_ne_zero (pow_ne_zero _ hw0) fun h => ?_
  have := valuation_aeval_eq_one_of_coeff_zero_ne_zero g hw hq
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem transcendental_of_valuation_lt_one (g : ValuedGround kk) {w : g.Eb} (hw0 : w ≠ 0) (hw : g.vE w < 1) : Transcendental kk w := by
  rintro ⟨P, hP0, hP⟩
  exact aeval_ne_zero_of_valuation_lt_one g hw0 hw hP0 hP

theorem isAlgebraic_adjoin_of_valuation_lt_one (g : ValuedGround kk) {w : g.Eb} (hw0 : w ≠ 0) (hw : g.vE w < 1) (x : g.Eb) : IsAlgebraic (Algebra.adjoin kk {w}) x := by
  have i1 : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => g.π) :=
    algebraicIndependent_unique_type_iff.2 (transcendental_of_valuation_lt_one g g.π_ne g.π_lt)
  have i2 : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => w) :=
    algebraicIndependent_unique_type_iff.2 (transcendental_of_valuation_lt_one g hw0 hw)
  have b1 : IsTranscendenceBasis kk (fun _ : PUnit.{u+1} => g.π) :=
    i1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨by rw [Set.range_const]; exact isAlgebraic_adjoin_uniformizer g⟩
  have b2 : IsTranscendenceBasis kk (fun _ : PUnit.{u+1} => w) :=
    i2.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← b1.cardinalMk_eq_trdeg])
  have := b2.isAlgebraic.isAlgebraic x
  rwa [Set.range_const] at this

theorem exists_eval₂_eq_zero_of_valuation_lt_one (g : ValuedGround kk) {w : g.Eb} (hw0 : w ≠ 0) (hw : g.vE w < 1) (x : g.Eb) :
    ∃ Q : kk[X][X], Q ≠ 0 ∧ eval₂ ((aeval w : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb) x Q = 0 := by
  obtain ⟨P, hP0, hP⟩ := isAlgebraic_adjoin_of_valuation_lt_one g hw0 hw x
  let f : kk[X] →+* Algebra.adjoin kk {w} :=
    ((aeval w : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb).codRestrict (Algebra.adjoin kk {w})
      (fun a => aeval_mem_adjoin_singleton kk w)
  have hf : Function.Surjective f := by
    rintro ⟨c, hc⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective f hf P
  refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
  rw [← hQ, aeval_def, eval₂_map] at hP
  exact hP

end Desingularization.SemistableReduction.LevelSubrings

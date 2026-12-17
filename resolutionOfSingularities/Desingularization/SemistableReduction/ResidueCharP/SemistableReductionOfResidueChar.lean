import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals

theorem natCast_pow_sub_one_eq_one_of_charP_ne (C : Type u) [Field C] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [CharP C q] (hpq : q ≠ p) : (p : C) ^ (q - 1) = 1 := by
  have h0 : (p : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h)
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  have h2 := congrArg (ZMod.castHom (dvd_refl q) C) h1
  simpa using h2

theorem charZero_or_charP_of_valuation_lt_one (C : Type u) [Field C] (p : ℕ) [Fact p.Prime]
    (vC : Valuation C ℝ≥0) (h : vC (p : C) < 1) : CharZero C ∨ CharP C p := by
  obtain ⟨q, hq⟩ := CharP.exists C
  rcases CharP.char_is_prime_or_zero C q with hq' | hq'
  · by_cases hpq : q = p
    · subst hpq; exact Or.inr hq
    · exfalso
      have : Fact q.Prime := ⟨hq'⟩
      have h1 := natCast_pow_sub_one_eq_one_of_charP_ne C p q hpq
      have h2 : vC (p : C) ^ (q - 1) = 1 := by rw [← map_pow, h1, map_one]
      have h3 : q - 1 ≠ 0 := by have := hq'.two_le; omega
      rcases pow_eq_one_iff.1 h2 with h4 | h4
      · exact absurd h4 (ne_of_lt h)
      · exact h3 h4
  · subst hq'
    exact Or.inl (CharP.charP_to_charZero C)

theorem residueChar_iff_mixedChar_and_posChar : Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} ↔ (Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsMixedChar.{u} ∧ Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro p _ C _ _ vC hG hp L _ _ v hv
      exact H p C vC hG hp L v hv
    · intro p _ C _ _ vC hG L _ _ v hv
      refine H p C vC hG ?_ L v hv
      rw [CharP.cast_eq_zero C p, map_zero]; exact zero_lt_one
  · rintro ⟨H0, Hp⟩ p _ C _ vC hG hp L _ _ v hv
    rcases charZero_or_charP_of_valuation_lt_one C p vC hp with h | h
    · exact H0 p C vC hG hp L v hv
    · exact Hp p C vC hG L v hv

theorem semistableReductionEveryDvrCharP_of_residueCharP : SemistableReductionOfResidueCharP.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.SemistableReductionEveryDvrCharP.{u} := by
  intro H p _ O _ _ _ _
  refine H p O ?_
  rw [CharP.cast_eq_zero O p]; exact zero_mem _

theorem semistableReductionLocalRingOfCurve_of_residueCharP : SemistableReductionOfResidueCharP.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.SemistableReductionLocalRingOfCurve.{u} := by
  intro H p _ k _ _ _ O _ _ _ _ _ _
  refine H p O ?_
  have : (p : O) = algebraMap k O (p : k) := (map_natCast _ _).symm
  rw [this, CharP.cast_eq_zero k p, map_zero]; exact zero_mem _

theorem hasSemistableReductionPowerSeries_of_residueCharP : SemistableReductionOfResidueCharP.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReductionPowerSeries.{u} := by
  intro H p _ k _ _ _
  refine H p (PowerSeries k) ?_
  have : (p : PowerSeries k) = algebraMap k (PowerSeries k) (p : k) := (map_natCast _ _).symm
  rw [this, CharP.cast_eq_zero k p, map_zero]; exact zero_mem _

theorem semistableReductionHenselian_of_residueCharP : SemistableReductionOfResidueCharP.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.SemistableReductionHenselian.{u} := by
  intro H p _ O _ _ _ _ _ _ _
  refine H p O ?_
  rw [CharP.cast_eq_zero O p]; exact zero_mem _

theorem semistableReductionMixedCharacteristic_of_residueCharP : SemistableReductionOfResidueCharP.{u} → SemistableReductionMixedCharacteristic.{u} := by
  intro H p _ O _ _ _ _ hp
  exact H p O hp

theorem semistableReductionOfAlgClosedResidueField_of_residueCharP : SemistableReductionOfResidueCharP.{u} → SemistableReductionOfAlgClosedResidueField.{u} := by
  intro H p _ O _ _ _ hp _
  exact H p O hp

theorem SemistableReductionEtaleLocallyStandard.hasSemistableReduction (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    SemistableReductionEtaleLocallyStandard O → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O := by
  intro H X₀ f _ _ _ _ hs
  obtain ⟨E', i1, i2, i3, i4, i5, M, i6, i7, a, W, π, U, h1, h2, h3, h4, h5, h6, _⟩ := H X₀ f hs
  exact ⟨E', i1, i2, i3, i4, i5, M, i6, i7, a, W, π, U, h1, h2, h3, h4, h5, h6⟩

theorem semistableReductionOfResidueCharP_of_etaleLocallyStandard : SemistableReductionEtaleLocallyStandardOfResidueCharP.{u} → SemistableReductionOfResidueCharP.{u} := by
  intro H p _ O _ _ _ hp
  exact SemistableReductionEtaleLocallyStandard.hasSemistableReduction O (H p O hp)

end Desingularization.SemistableReduction.LevelIdeals

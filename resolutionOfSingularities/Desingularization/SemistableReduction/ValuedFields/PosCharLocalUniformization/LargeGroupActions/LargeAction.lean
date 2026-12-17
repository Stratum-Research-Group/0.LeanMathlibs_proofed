import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ExtensionHypothesisCounterexample

theorem norm_castHom_eq_one {P : Type u} [NormedField P] (p : ℕ) [Fact p.Prime] [CharP P p]
    {a : ZMod p} (ha : a ≠ 0) : ‖ZMod.castHom (dvd_refl p) P a‖ = 1 := by
  have h1 : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have h2 : ‖ZMod.castHom (dvd_refl p) P a‖ ^ (p - 1) = 1 := by
    rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
  have hp : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).1 h2

theorem norm_natCast_eq_one {P : Type u} [NormedField P] (p : ℕ) [Fact p.Prime] [CharP P p] (n : ℕ)
    (hn : (n : ZMod p) ≠ 0) : ‖(n : P)‖ = 1 := by
  have h := norm_castHom_eq_one (P := P) p hn
  rwa [map_natCast] at h

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ExtensionHypothesisCounterexample

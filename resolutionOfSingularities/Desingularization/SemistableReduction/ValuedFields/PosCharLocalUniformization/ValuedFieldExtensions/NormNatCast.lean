import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LargeGroupActions.LargeAction
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension

theorem norm_natCast_of_not_dvd {P : Type u} [NormedField P] (p : ℕ) [Fact p.Prime] [CharP P p]
    {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : P)‖ = 1 :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ExtensionHypothesisCounterexample.norm_natCast_eq_one p n fun h => hn ((ZMod.natCast_eq_zero_iff n p).1 h)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension

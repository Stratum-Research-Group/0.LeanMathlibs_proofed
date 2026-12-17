import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.DerivationVanishing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.LogarithmicDerivation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.GoodBridge
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem dense_of_isAlgClosedNontrivialCountableValued (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (a b : ℝ≥0) (ha : 0 < a)
    (hab : a < b) : ∃ γ : k, a < (w.comap (algebraMap k Ω)) γ ∧ (w.comap (algebraMap k Ω)) γ < b := by
  obtain ⟨γ, _, hlo, hhi⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG ha hab
  exact ⟨γ, hlo, hhi⟩

theorem near_iSup [CharZero k] (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : HasNearSupremum k Ω w := by
  intro K _ hT n hn E hE
  obtain ⟨s, hs⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.hasTranscendenceBasisOfCard_of hn
  obtain ⟨t, d, G, hB⟩ := exists_good_element (v := restrict w K) hT s hs (fun _ => rfl) (dense_of_isAlgClosedNontrivialCountableValued hG) hE
  exact ⟨fun i => ⟨(t i : Ω), (t i).2, G.le_one i⟩, hB, G.ge, d, G.dual, G.bound⟩

theorem forall_near_iSup : UniversalNearSupremum.{u} := fun _ _ _ _ _ _ _ _ _ _ _ hG _ => near_iSup hG

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

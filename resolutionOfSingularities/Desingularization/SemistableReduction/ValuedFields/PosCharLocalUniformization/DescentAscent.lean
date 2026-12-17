import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationComposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BlockTensorProduct
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

theorem posCharLocalUniformizationMonomialDenominators_of_descend_ascend
    (hAmb : ∀ (k : Type u) [Field k], LocalUniformization.ambient k)
    (hX : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (Ω : Type u) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
      LocalUniformization.LocalUniformizationTransfer k Ω w ∧ LocalUniformization.SemistableModelExists k Ω w ∧ LocalUniformization.AbhyankarInequality k Ω w)
    (hTP : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (n : ℕ),
      AdditiveCurves.AmbientSpaces k fun Ω _ _ w => LocalUniformization.TowerLocalUniformization k Ω w n)
    : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} :=
  LocalUniformization.posCharLocalUniformizationMonomialDenominators_of_compose (fun p _ k _ _ n => LocalUniformization.forall_localUniformization_of_compose (hAmb k) (fun Ω _ _ _ w hw => by
    have : IsAlgClosed k := hw.1
    have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
    obtain ⟨a, b, c⟩ := hX p k Ω w hw
    exact ⟨a, b, c, fun n => hTP p k n Ω w⟩) n) LocalUniformization.localUniformization_compose_finite

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

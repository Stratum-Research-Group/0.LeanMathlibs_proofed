import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.DescentAscent
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartComparison
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ExtensionInvariants
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

theorem posCharLocalUniformizationMonomialDenominators_of_hasTranscendenceBasisOfCard
    (hSemistableModelExists : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (Ω : Type u) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → LocalUniformization.SemistableModelExists k Ω w)
    (hAbhyankarInequality : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (Ω : Type u) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → LocalUniformization.AbhyankarInequality k Ω w)
    (hTowerLocalUniformization : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (n : ℕ),
      AdditiveCurves.AmbientSpaces k fun Ω _ _ w => LocalUniformization.TowerLocalUniformization k Ω w n) : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} :=
  posCharLocalUniformizationMonomialDenominators_of_descend_ascend (fun _ _ => ValuedFieldExtensions.exists_valuation_extension_invariants)
    (fun p _ k _ _ Ω _ _ _ w hw => ⟨ValuationCharts.localUniformizationTransfer k Ω w, hSemistableModelExists p k Ω w hw, hAbhyankarInequality p k Ω w hw⟩) hTowerLocalUniformization

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

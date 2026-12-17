import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.OpenEmbeddingInvariance
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.ResidueLift
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

theorem henselization_trdeg_eq {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} (hp : p.Prime)
    (hS : LocalUniformizationSetting p w C) : LocalUniformization.IsHenselizationInvariant (↥C) Ω w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (algebraMap C Ω).charP (algebraMap C Ω).injective p
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField C := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed C
  exact ValuationCharts.ChartConstruction.henselization_invariant p hS.2.2.2

theorem forall_isOpen : IsOpenEmbeddingEverywhere.{u} := fun p hp _ _ w C hS => ⟨HenselizationPrimitiveElement.residue_lift_eq p w C, henselization_trdeg_eq hp hS⟩

theorem trdeg_eq_rationalRank_add (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    LocalUniformization.AbhyankarInequality k Ω w :=
  trdeg_eq_rationalRank_add_of_isOpen forall_isOpen p hg

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

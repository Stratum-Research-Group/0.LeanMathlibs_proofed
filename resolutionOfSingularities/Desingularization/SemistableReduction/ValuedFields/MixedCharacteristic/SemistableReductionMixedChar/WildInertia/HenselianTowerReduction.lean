import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.FiniteFieldTower
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ThinThickDichotomy.HenselizationValueGroup
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

theorem of_henselian {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hG : type_of% (Or.resolve_left (_ : trivialValuation k Ω w) _)) (hp1 : w (p : Ω) < 1)
    (hHS : ExistsSimpleGeneratorOfHenselization (k := k) w) : SemistableReductionAlongStableTowers k Ω w p := by
  intro hA1 L
  have hp : p.Prime := Fact.out
  have : IsAlgClosed k := hG.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hw : trivialValuation k Ω w := Or.inr hG
  exact of_tower hHS (tower_finite exists_primitive_element (exists_extension_of_residue_degree hp hp1) (exists_extension_of_prime_degree hp hp1) hA1 (AlgebraicallyClosedValuedField.ringEquiv_lift hw)) (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw)
    (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy.isIso_of_isAlgClosedNontrivialCountableValued hw) L

theorem forall_of_tower (h : SemistableReductionMixedChar.{u} fun _ k _ Ω _ _ w => ExistsSimpleGeneratorOfHenselization (k := k) w) : SemistableReductionAlongAllTowers.{u} :=
  fun p _ k _ _ Ω _ _ _ w hG hp1 => of_henselian hG hp1 (h p k Ω w hG hp1)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers

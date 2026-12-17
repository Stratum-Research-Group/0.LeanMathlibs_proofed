import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationIsometry
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationComplete
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselizationValueGroup
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem valuation_isIso {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharZero k]
    (hw : trivialValuation k Ω w) (hHBasic : HenselizationUniversalProperty k Ω w) : HenselizationHasIsomorphicValueGroup k Ω w := by
  intro F E hE
  have hG := ((hHBasic F).2.2.2 E hE).2.1
  exact HenselianIsomorphism.hasIsomorphicValueGroup_henselization w E p hG

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations

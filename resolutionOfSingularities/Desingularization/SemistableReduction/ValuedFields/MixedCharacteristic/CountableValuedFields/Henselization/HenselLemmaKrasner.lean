import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ExtensionInvariants
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ImageValuationRing
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootContinuity
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationHenselian
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselLemma
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RankTranscendenceBound
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselizationValuationIso
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselLemma
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

variable (p : ℕ) [Fact p.Prime] [CharZero k]
include p

theorem isIso_of_valuation (hw : trivialValuation k Ω w) : HenselizationHasIsomorphicValueGroup k Ω w :=
  valuation_isIso (p := p) hw (isHenselian_iff_exists_root hw)

theorem krasner_approximation (hw : trivialValuation k Ω w) : KrasnerApproximation k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.krasner_approximation hw (isHenselian_iff_exists_root hw) (isIso_of_valuation p hw) (ringEquiv_lift hw)

theorem hensel_lemma (hw : trivialValuation k Ω w) : HenselLemma k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.hensel_lemma hw (isHenselian_iff_exists_root hw) (newtonPolygon_slopes hw) (isIso_of_valuation p hw)

theorem isHenselian (hw : trivialValuation k Ω w) : LocalUniformization.HenselizationIsImmediate k Ω w :=
  isHenselian_henselization hw (isHenselian_iff_exists_root hw) (hensel_lemma p hw) (isIso_of_valuation p hw) (ringEquiv_lift hw)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselLemma

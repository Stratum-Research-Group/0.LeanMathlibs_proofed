import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.DerivationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationFiniteExtension
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem derivation_extend (hw : trivialValuation k Ω w) : DerivationExtends k Ω w := exists_derivation_extension hw

theorem exists_derivation_transcendental (hw : trivialValuation k Ω w) : DerivationTranscendental k Ω w := exists_derivation_of_transcendental hw (isHenselian_iff_exists_root hw)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem isSeparable_iff_derivation (hw : trivialValuation k Ω w) : SeparabilityCriterion k Ω := isSeparable_iff_derivation_vanish (p := p) hw

theorem isHenselian_of_isAlgebraicallyClosed (hw : trivialValuation k Ω w) : LocalUniformization.LocalUniformizationOfImmediate k Ω w :=
  exists_unique_valuation_extension hw (isHenselian_iff_exists_root hw) (isHenselian_of_ringEquiv p hw) (ringEquiv_lift hw) (isHenselian_of_finite p hw)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

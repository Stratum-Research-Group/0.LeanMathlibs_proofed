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
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem isHenselian_iff_exists_root (hw : trivialValuation k Ω w) : HenselizationUniversalProperty k Ω w := henselization_isHenselian hw

theorem newtonPolygon_slopes (hw : trivialValuation k Ω w) : NewtonPolygon Ω w := newtonPolygon_slopes_eq_valuation_roots hw

theorem isAlgebraicallyClosed_algebraicClosure (hw : trivialValuation k Ω w) : AlgebraicClosureExtension k Ω w := exists_extension_algebraicClosure hw

theorem rationalRank_add_residueTrdeg_le (hw : trivialValuation k Ω w) : LocalUniformization.IsAbhyankar k Ω w := ratRank_add_trdeg_le_trdeg hw

theorem ramificationIndex_mul_inertiaDegree_le (hw : trivialValuation k Ω w) : RationalRankResidueTranscendenceDegreeBounds k Ω w :=
  rationalRankResidueTranscendenceDegreeBounds hw (rationalRank_add_residueTrdeg_le hw)

theorem ringEquiv_lift (hw : trivialValuation k Ω w) : IsomorphismLifts k Ω w := valuedIso_lift hw

theorem krasner_lemma (hw : trivialValuation k Ω w) : KrasnerLemma k Ω w := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.krasner_lemma hw

theorem isHenselian_of_lift (hw : trivialValuation k Ω w) : HenselizationIsImmediate k Ω w := exists_extension_valuation_le_one hw (isHenselian_iff_exists_root hw)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem isHenselian_of_ringEquiv (hw : trivialValuation k Ω w) : HenselizationHasIsomorphicValueGroup k Ω w :=
  henselizations_isomorphic (p := p) hw (isHenselian_iff_exists_root hw)

theorem krasner_approximation (hw : trivialValuation k Ω w) : KrasnerApproximation k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.krasner_approximation hw (isHenselian_iff_exists_root hw) (isHenselian_of_ringEquiv p hw) (ringEquiv_lift hw)

theorem hensel_simple_root (hw : trivialValuation k Ω w) : HenselLemma k Ω w :=
  hensel_lemma hw (isHenselian_iff_exists_root hw) (newtonPolygon_slopes hw) (isHenselian_of_ringEquiv p hw)

theorem isHenselian_of_finite (hw : trivialValuation k Ω w) : HenselizationOfFiniteExtension k Ω w :=
  finiteDimensional_henselization_adjoin hw (isHenselian_iff_exists_root hw) (hensel_simple_root p hw)

theorem isHenselian_tfae (hw : trivialValuation k Ω w) : LocalUniformization.HenselizationIsImmediate k Ω w :=
  isHenselian_henselization hw (isHenselian_iff_exists_root hw) (hensel_simple_root p hw) (isHenselian_of_ringEquiv p hw) (ringEquiv_lift hw)

theorem isAlgebraicallyClosed_residueField (hw : trivialValuation k Ω w) : LocalUniformization.LocalUniformizationOfAlgebraic k Ω w p := exists_root_near_of_coeff_near hw

theorem divisible_valueGroup (hw : trivialValuation k Ω w) : LocalUniformizationOfHasPositiveCorank k Ω w p := valuation_sub_root_le hw

theorem exists_extension_valuation (hw : trivialValuation k Ω w) : LocalUniformizationOfIsImmediate k Ω w p := valuation_coeff_le_of_roots hw

theorem valuation_extension_unique (hw : trivialValuation k Ω w) : LocalUniformization.LocalUniformizationOfSeparable k Ω w p :=
  exists_root_mem_ball hw (isHenselian_iff_exists_root hw) (isHenselian_of_ringEquiv p hw)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

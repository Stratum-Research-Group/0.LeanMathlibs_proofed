import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedHenselian
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.MultivariateHensel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicExtensionCharP
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem hensel_newton (hw : trivialValuation k Ω w) : MultivariateHenselLemma k Ω w := hensel_lemma_multivariate hw (isHenselian_iff_exists_root hw)

theorem isAlgebraicallyClosed_of_residueField (p : ℕ) [Fact p.Prime] [CharP k p] (hw : trivialValuation k Ω w) (h : ValuationCharts.IsDualBasis k Ω w) : LocalUniformization.LocalUniformizationOfRankOne k Ω w p :=
  exists_algebraic_extension_charP hw (valuation_extension_unique p hw) h

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField

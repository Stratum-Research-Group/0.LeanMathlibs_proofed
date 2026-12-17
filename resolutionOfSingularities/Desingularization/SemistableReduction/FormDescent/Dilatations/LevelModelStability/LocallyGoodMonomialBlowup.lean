import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupLogChartPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Mathlib
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isLocallyGood_normalizedBlowup_of_monomial (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hM : LogChartMonomialsUnitTimesTerm.{u})
    (X' : ModelSpace L.valuation L.FormField) (J : IdealSheaf L.valuation L.FormField) (hX : IsSeparatedVariety X') (hJ : IsCoherentIdealSheaf X' J) (hπ : ContainsUniformizerPow L X' J)
    (S : Subalgebra L.valuation.integer L.FormField) (hlg : IsLogChartPoint L X' S) (hm : IsMonomialAt L J S)
    (S' : Subalgebra L.valuation.integer L.FormField) (hS' : S' ∈ normalizedBlowup X' J) (hdom : Dominates S' S) : IsLogChartPoint L (normalizedBlowup X' J) S' :=
  isLocallyGood_normalizedBlowup_of_cases L hB hN (polytopeCutDichotomy L.toDiscreteSubfieldOver) (saturationNormalEtale_of_specLocalization L hB) (monomialIdealGeneratedByTermsNear_of_logChartMonomials L hB hM)
    (logChartAway_of_specLocalization L hB) X' J hX hJ hπ S hlg hm S' hS' hdom

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

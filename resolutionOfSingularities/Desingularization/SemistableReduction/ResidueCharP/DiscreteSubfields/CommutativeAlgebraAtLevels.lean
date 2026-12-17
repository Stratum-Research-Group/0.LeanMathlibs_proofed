import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartProperties

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsTrueOnDiscreteSubfieldsOverCharZero (P : ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k], Prop) : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) [CharZero g.Eb] (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B), P L.E L.valuation

def IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG (P : ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k], Prop) : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ∀ (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B), P L.E L.valuation

def IsTrueOnDiscreteSubfieldsAlgClosedCharZero (P : ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k], Prop) : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] (L : DiscreteSubfield g), P L.E L.valuation

structure CommutativeAlgebraAtLevels : Prop where
  coh : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk
  complementOfOpenIsZeroLocus : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus vk
  coefFG : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk
  etRelLev : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel vk
  rft : IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk
  kr : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne vk
  pit : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint vk
  ht1Inter : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations vk
  domRk1 : IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation vk
  dimV : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint vk
  transLev : IsTrueOnDiscreteSubfieldsOverCharZero.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk
  coefFGComb : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk
  contrFG : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate.ContractionFinitelyGenerated vk
  cuFG : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CloseUpSpanFG vk
  mLocal : IsTrueOnDiscreteSubfieldsAlgClosedCharZero.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms vk
  levEx : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk

theorem algebraFamilyMonoidHypotheses_of_normalizationIsFG (h : CommutativeAlgebraAtLevels.{u}) (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] (hR : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (L : DiscreteSubfield g) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses L.valuation where
  alg :=
    { coh := h.coh kk g _ L, complementOfOpenIsZeroLocus := h.complementOfOpenIsZeroLocus kk g _ L, coefFG := h.coefFG kk g _ L, move_finite_level := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase L.valuation, etRelLev := h.etRelLev kk g _ L
      normFin := Desingularization.SemistableReduction.LevelSubrings.normalizationFinite_of_normalizationIsFG L.valuation (h.rft kk g hR _ L), kr := h.kr kk g _ L, minimalPrimes_finite := Desingularization.SemistableReduction.LevelSubrings.chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield L.valuation, pit := h.pit kk g _ L
      ht1Inter := h.ht1Inter kk g _ L, domRk1 := h.domRk1 kk g hR _ L, dimV := h.dimV kk g _ L }
  fam := { extLev := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extensionMapsFieldOfDefinitionToPowerSeries L.valuation, transLev := h.transLev kk g _ L, coefFGComb := h.coefFGComb kk g _ L, contrFG := h.contrFG kk g _ L }
  cuFG := h.cuFG kk g _ L
  m1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  m2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.saturationOfGeneratorsIsPolytopeMonoid
  faceCutOutByVertices := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.faceCutOutByVertices
  exists_jacobian_parameters_at_prime_over_integers := DiscreteSubfield.existsJacobianParametersAtPrimeOverIntegers L
  taylorStableIdealEqSpan := h.mLocal kk g L
  levEx := h.levEx kk g _ L

theorem propertiesAtAllLevels_of_normalizationIsFG (h : CommutativeAlgebraAtLevels.{u}) (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] (hR : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) :
    PropertiesAtAllLevels g := ⟨fun L => algebraFamilyMonoidHypotheses_of_normalizationIsFG h kk g hR L, fun L n => DiscreteSubfield.exists_valuation_eq_one_pairwise_sub L n⟩

theorem PropertiesAtAllLevels.specLocalizationProperties {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.LogChartAxioms.specLocalizationProperties L.valuation (h.openE L) (h.inf L)

theorem PropertiesAtAllLevels.varietyProperties {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.LogChartAxioms.varietyProperties L.valuation (h.openE L) (h.inf L)

theorem PropertiesAtAllLevels.idealSheafProperties {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.LogChartAxioms.idealSheafProperties L.valuation (h.openE L) (h.inf L)

theorem PropertiesAtAllLevels.normalizedBlowupProperties {kk : Type u} [Field kk] {g : RankOneBase kk} [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.LogChartAxioms.normalizedBlowupProperties L.valuation (h.openE L) (h.inf L)

end Desingularization.SemistableReduction.LevelIdeals

import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

structure LevelPropertiesOfDiscrete {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop where
  valuedFieldFoundations : ∀ L : DiscreteSubfield g, ValuedFieldAxioms.ValuedFieldFoundations L.valuation
  inf : ∀ L : DiscreteSubfield g, ∀ n : ℕ, ∃ l : Fin n → L.E, (∀ i, L.valuation (l i) = 1) ∧ ∀ i j, i ≠ j → L.valuation (l i - l j) = 1
  nf : ∀ (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite M.valuation M.FormField
  nft : ∀ (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite M.valuation (RatFunc M.FormField)

theorem LevelPropertiesOfDiscrete.specLocalization_properties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.specLocalization_properties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.grading_properties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.grading_properties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.varietyProperties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.varietyProperties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.idealSheafProperties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.idealSheafProperties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.krullDomainProperty (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.krullDomainProperty L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.coeffSpanProperties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.coeffSpanProperties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.extendByClosureProperties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.extendByClosureProperties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.logChartNearGoodPoint (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.logChartNearGoodPoint L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.termMemMonomialsAndNonUnitIff (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.termMemMonomialsAndNonUnitIff L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.monomialEqUnitMulTerm (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.monomialEqUnitMulTerm L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.chartExponentMemUnitFaceGroup (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.chartExponentMemUnitFaceGroup L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.torusPresentationProperties (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.torusPresentationProperties L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.logChartBaseChange (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.logChartBaseChange L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.logChartGoodAtVerticalPoints (h : LevelPropertiesOfDiscrete g) (L : DiscreteSubfield g) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints L.valuation :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.logChartGoodAtVerticalPoints L.valuation (h.valuedFieldFoundations L) (h.inf L)

theorem LevelPropertiesOfDiscrete.normalizationFinite (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.normalizationFinite M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.integralClosureProperties (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.integralClosureProperties M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.taylorExpansionStable (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.taylorExpansionStable M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.normalizedBlowupCharts (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.normalizedBlowupCharts M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.normalizedBlowupIdentities (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.normalizedBlowupIdentities M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.iteratedBlowupEqBlowup (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedBlowupEqBlowup M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.iteratedBlowupEqBlowup M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

theorem LevelPropertiesOfDiscrete.modelProperties (h : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ModelProperties M.valuation M.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.ValuedFieldAxioms.modelProperties M.valuation (h.valuedFieldFoundations M.toDiscreteSubfieldOver) (h.inf M.toDiscreteSubfieldOver) M.FormField (h.nf K M) (h.nft K M)

def OpenConditionDiscreteAtLevels : Prop := ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (L : DiscreteSubfield g),
  Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.VerticalCoordinates.PolynomialCoordinatesAtVerticalPrimes L.valuation → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms L.valuation → ValuedFieldAxioms.ValuedFieldFoundations L.valuation

def LevelPropertiesOfDiscreteForAllBases : Prop := ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → LevelPropertiesOfDiscrete g

theorem levelPropertiesOfDiscrete_forall_of_normalizationFinite (h1 : NormalizationFiniteAtForm.{u}) (h2 : NormalizationFiniteAtRatFunc.{u}) (h3 : PolynomialCoordinatesAtVerticalPrimesOfLevels.{u}) (h4 : TaylorSeparationAtEveryLevel.{u}) (h5 : OpenConditionDiscreteAtLevels.{u})
    (h6 : LevelResidueFieldInfinite.{u}) : LevelPropertiesOfDiscreteForAllBases.{u} := fun kk _ _ g hR =>
  ⟨fun L => h5 kk g L (h3 kk g L) (h4 kk g L), h6 kk g, fun K _ _ M => h1 kk g K M hR, fun K _ _ M => h2 kk g K M hR⟩

end Desingularization.SemistableReduction.LevelIdeals

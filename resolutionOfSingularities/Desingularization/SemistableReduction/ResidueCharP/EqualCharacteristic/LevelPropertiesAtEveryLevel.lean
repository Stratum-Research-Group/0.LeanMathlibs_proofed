import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

abbrev NormalizationFiniteAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite M.valuation M.FormField
abbrev IntegralClosureAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties M.valuation M.FormField
abbrev NormalizedBlowupAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts M.valuation M.FormField
abbrev IteratedNormalizedBlowupAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities M.valuation M.FormField
abbrev BlowupAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedBlowupEqBlowup M.valuation M.FormField
abbrev ModelAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ModelProperties M.valuation M.FormField
abbrev TaylorExpansionStableAtEveryLevel (g : RankOneBase kk) : Prop := ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable M.valuation M.FormField

theorem normalizationFiniteAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : NormalizationFiniteAtEveryLevel g := fun M => h.normalizationFinite M
theorem integralClosureAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : IntegralClosureAtEveryLevel g := fun M => h.integralClosureProperties M
theorem normalizedBlowupAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : NormalizedBlowupAtEveryLevel g := fun M => h.normalizedBlowupCharts M
theorem iteratedNormalizedBlowupAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : IteratedNormalizedBlowupAtEveryLevel g := fun M => h.normalizedBlowupIdentities M
theorem blowupAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : BlowupAtEveryLevel g := fun M => h.iteratedBlowupEqBlowup M
theorem modelAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : ModelAtEveryLevel g := fun M => h.modelProperties M
theorem taylorExpansionStableAtEveryLevel_of_levelPropertiesOfDiscrete {g : RankOneBase kk} (h : LevelPropertiesOfDiscrete g) : TaylorExpansionStableAtEveryLevel g := fun M => h.taylorExpansionStable M

end Desingularization.SemistableReduction.LevelIdeals

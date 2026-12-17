import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def PresentationPreserves {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (I : Set L.FormField) : Prop :=
  ∀ f ∈ I, ∀ d, ∃ c ∈ I, L.incl c = coeff d (p.τ (L.incl f))

def IsPresentationAt (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (S : Subalgebra L.valuation.integer L.FormField) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K) : Prop :=
  p = A.c.tor ∨ ∃ m ∈ A.c.M, ∃ i, p = m.p i ∧ L.restrictSubalgebra (m.A i) ≤ S

def IsStrictlyStable (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  ∀ S ∈ V', ∀ p, IsPresentationAt A L S p → PresentationPreserves L p (𝔍 S)

def IsGraded (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (A' : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∀ f ∈ A', ∃ (s : Finset (Fin A.j → ℤ)) (c : (Fin A.j → ℤ) → L.FormField), (∀ l ∈ s, c l ∈ A' ∧ L.incl (c l) ∈ A.F.G.pc l) ∧ f = ∑ l ∈ s, c l

def IsCoveredByGradedCharts (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) : Prop :=
  ∀ S ∈ Y, ∃ A', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsGraded A L A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ Y

structure IsAdmissibleLevel (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) : Prop where
  cov : IsCoveredByFormCharts L A.variety
  var : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace A.variety)
  inv : IsCoveredByGradedCharts A L (L.formSpace A.variety)
  hor : ∀ S ∈ L.formSpace A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → IsLogChartPoint L (L.formSpace A.variety) S
  tor : PresentationPreserves L A.c.tor Set.univ
  pres : ∀ m ∈ A.c.M, ∀ i, IsChartDefinedOverForm L (m.A i) ∧ PresentationPreserves L (m.p i) Set.univ ∧ (m.p i).T ∈ Set.range L.incl

structure DefinesLevelModel (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (L.formSpace A.variety) 𝔰
  pow : ContainsUniformizerPow L (L.formSpace A.variety) 𝔰
  sst : IsStrictlyStable A L (L.formSpace A.variety) 𝔰

noncomputable abbrev levelModel (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (L.formSpace A.variety) 𝔰

noncomputable def extendedIdeal {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K :=
  fun R => L.extendIdeal R (𝔰 (L.restrictSubalgebra R))

def IsCenterInFunctionFieldForm {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) (S : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∀ f ∈ S, L.incl f ∈ z.R ∧ z.v (L.incl f) ≤ 1 ∧ (z.v (L.incl f) < 1 ↔ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)

noncomputable def idealNormAt {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (S : Subalgebra L.valuation.integer L.FormField)
    (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) : ℝ := sSup ((fun f => z.v (L.incl f)) '' 𝔍 S)

end Desingularization.SemistableReduction.LevelIdeals

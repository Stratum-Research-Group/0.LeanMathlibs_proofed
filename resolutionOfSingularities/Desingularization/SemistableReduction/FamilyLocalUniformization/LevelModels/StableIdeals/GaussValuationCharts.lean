import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

universe u

structure ChartLocalizationPremises {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE
  idls : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE
  normalizedBlowup : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE
  nbl2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty g.vE
  ptf : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties g.vE
  model : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE
  ltop : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology g.vE
  locKeep : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure g.vE
  modelUp : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StableIdealOnModelDescends g.vE
  closeSt : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExtendStableIdealFromOpen g.vE
  stabBasic : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE
  seeCalc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE
  stableOps : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations g.vE
  locEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization g.vE
  localizationProperties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties g.vE

noncomputable abbrev centerIdeal {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul J (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M))

structure BlowupLocalization {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) where
  F2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  c2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F2 F2.X
  pp2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F2
  FP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  cP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain FP FP.X
  ppP : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal FP
  loc2 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization A.F F2 A.c c2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)
  X2 : F2.X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)
  locP : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization F2 FP c2 cP Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal
  XP : FP.X = {R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety b R}

abbrev BlowupLocalization.toUniformizerFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} {M : ℕ} (Y : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupLocalization A J b M) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE := ⟨A.K, A.j, Y.FP, Y.cP, Y.ppP⟩

def ExistsBlowupLocalization {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (m c : ℕ) (w η : A.Point) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → w ∈ A.F.normalizedTube → η ∈ A.levelSet w →
    η.R ≠ ⊤ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) → A.IsStableIdeal J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety b → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c b → (1 : A.K) ∈ b η.R →
    (∀ R ∈ A.variety, R ≤ η.R → (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ b R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π η.R R 0 c) →
    ∃ (M : ℕ) (Y : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupLocalization A J b M), Real.exp (-(M : ℝ)) < A.idealNorm (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) η ∧
      η.R ∈ Y.toUniformizerFrame.variety ∧ (1 : A.K) ∈ Y.toUniformizerFrame.F.π η.R ∧ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable Y.toUniformizerFrame.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) ∧ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStablePrincipalIdeal Y.toUniformizerFrame Y.toUniformizerFrame.F.π ∧
      (∀ R ∈ Y.toUniformizerFrame.variety, R ≤ η.R → (1 : A.K) ∈ Y.toUniformizerFrame.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates Y.toUniformizerFrame.F.π η.R R 0 c) ∧ Y.toUniformizerFrame.CodimLE m ∧ Y.toUniformizerFrame.ExtendsEquivalenceOnSmallerFrames m 0

def ExistsSeeingIdealOnOpenNeighborhood {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (w η : A.Point) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) (Y : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupLocalization A J b M) (Js : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K),
    w ∈ A.F.normalizedTube → η ∈ A.levelSet w → η.R ≠ ⊤ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) → A.IsStableIdeal J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety b → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c b →
    Real.exp (-(M : ℝ)) < A.idealNorm (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) η → η.R ∈ Y.toUniformizerFrame.variety →
    Y.toUniformizerFrame.IsStableIdeal Js → (∀ R ∈ Y.toUniformizerFrame.variety, (1 : A.K) ∈ Y.toUniformizerFrame.F.π R → (1 : A.K) ∈ Js R) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y.toUniformizerFrame.variety Js, R ≤ η.R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt Y.toUniformizerFrame.boundaryIdeal R) →
    ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'

def ExistsBlowupLocalizationOfChartLocalizationPremises {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationPremises g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupLocalization g
def ExistsSeeingIdealOnOpenNeighborhoodOfPremises {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationPremises g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingIdealOnOpenNeighborhood g

theorem chartsSupp_of_badIdeal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hBad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE) (hY : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupLocalization g)
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableBelowHorizontalRankZero g) (hN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingIdealOnOpenNeighborhood g) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE := by
  intro A m hcod hsm w hw η hη hne hsst J hJ
  obtain ⟨⟨hξX, hπξ, -⟩, -⟩ := hη.1
  obtain ⟨c, b, hc, hbI, hbS, hbξ, hcut⟩ := hBad A η.R hξX hπξ hne hsst
  obtain ⟨M, Y, hM, h1, h2, h3, h4, h5, h6, h7⟩ := hY A m c w η J b hcod hsm hw hη hne hsst hJ hbI hbS hbξ hcut
  obtain ⟨Js, hJs, hJu, hJsnc⟩ := hS Y.toUniformizerFrame η.R c m h1 hne h2 h3 h4 hc h5 h6 h7
  exact hN A w η J b M Y Js hw hη hne hsst hJ hbI hbS hM h1 hJs hJu hJsnc

def GaussValuationCharts {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (n : ℕ) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (m : ℕ), A.degreeZeroTrdeg ≤ n → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → ∀ w ∈ A.F.normalizedTube, ∀ η, A.c.IsGaussPoint w η → η ∈ A.levelSet w → η.R = ⊤ →
    ∀ J, A.IsStableIdeal J → ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'

theorem chartsAll_of_chartsSupp {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hGC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE)
    (hCS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE) (n : ℕ) (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationCharts g n) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n := by
  intro A m hn hcod hsm w hw J hJ
  obtain ⟨η, hg, hηc, -, -, hηs⟩ := hGC A w hw
  by_cases hne : η.R = ⊤
  · exact hV A m hn hcod hsm w hw η hg hηc hne J hJ
  · exact hCS A m hcod hsm w hw η hηc hne hηs J hJ

structure ChartLocalizationHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  chartLocalizationPremises : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationPremises g
  bad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE
  gauss : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE
  restrict : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE
  resType : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE
  delSt : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE
  levelCutExists : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g
  jacCut : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE
  noMem : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChainFamiliesEmptyOfHorizontal g
  resF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFieldIsFunctionField g
  minGen : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMinimalGenerators g
  jac : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodBlowupPrincipal g
  refine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinementOfPremises g
  desc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilatationDescentOfPremise g
  up : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelHypothesesImplySncBlowup g
  locY : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupLocalizationOfChartLocalizationPremises g
  openN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingIdealOnOpenNeighborhoodOfPremises g

structure LevelLocalizationHypotheses : Prop where
  quot : Desingularization.SemistableReduction.LevelSubrings.ExistsFormOfResidueField.{u}
  uniq : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormEqSpanOfLE.{u}
  spread : Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u}
  dnIdl : _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyExistsIdealForm.{u}

theorem chartsSupp_of_refineFamily {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE) (hg : Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g)
    (hLevelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g) (hl : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLocalizationHypotheses.{u}) (hd : Desingularization.SemistableReduction.LevelSubrings.SemistableDilatationRankZero kk) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationHypotheses g) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsSupp_of_badIdeal g h.bad (h.locY h.chartLocalizationPremises)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartLemma_of_jacobianStep_refine_descent g (h.levelCutExists hr hLevelTowerProperties.ex h.jacCut) h.noMem h.resF h.minGen h.restrict h.resType h.delSt h.jac
      (h.refine hr hg hl.quot hl.uniq hl.spread hl.dnIdl) (h.desc hr) hd (h.up hLevelTowerProperties.pts hLevelTowerProperties.g2 hLevelTowerProperties.norm hLevelTowerProperties.loc))
    (h.openN h.chartLocalizationPremises)

def ChartLocalizationHypothesesOfCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationHypotheses g

def DilationOfAlgClosedPosChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p], Desingularization.SemistableReduction.LevelSubrings.SemistableDilatationRankZero kk

def GaussValuationChartsOfHypotheses (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationCharts g n

theorem forall_chartsAll_of_chartsVal (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) (hChartLocalizationCharP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationHypothesesOfCharP.{u}) (hLevelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerPropertiesOfAlgClosed.{u}) (hl : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLocalizationHypotheses.{u})
    (hd : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilationOfAlgClosedPosChar.{u}) (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n :=
  fun p _ kk _ _ _ g hr hg t st n =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsAll_of_chartsSupp g (hChartLocalizationCharP p kk g).gauss (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsSupp_of_refineFamily g hr hg (hLevelTowerProperties p kk g) hl (hd p kk) (hChartLocalizationCharP p kk g)) n (hV p kk g hr hg t st n)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

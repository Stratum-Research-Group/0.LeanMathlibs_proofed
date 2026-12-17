import Desingularization.SemistableReduction.ResidueCharP.Dilatations.ValuativeGaussPointCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

structure ModelPropertiesOverValuation {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE
  idls : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE
  normalizedBlowupProperties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE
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

noncomputable abbrev localizationIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul J (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M))

structure LocalizationModel {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) where
  F2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  c2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F2 F2.X
  pp2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F2
  FP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  cP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain FP FP.X
  ppP : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal FP
  loc2 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization A.F F2 A.c c2 (localizationIdeal A J b M)
  X2 : F2.X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (localizationIdeal A J b M)
  locP : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization F2 FP c2 cP Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal
  XP : FP.X = {R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (localizationIdeal A J b M) | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety b R}

abbrev LocalizationModel.toFrame {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} {M : ℕ} (Y : LocalizationModel A J b M) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE := ⟨A.K, A.j, Y.FP, Y.cP, Y.ppP⟩

def ExistsLocalizationModel {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (m c : ℕ) (w η : A.Point) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → w ∈ A.F.normalizedTube → η ∈ A.levelSet w →
    η.R ≠ ⊤ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) → A.IsStableIdeal J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety b → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c b → (1 : A.K) ∈ b η.R →
    (∀ R ∈ A.variety, R ≤ η.R → (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ b R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π η.R R 0 c) →
    ∃ (M : ℕ) (Y : LocalizationModel A J b M), Real.exp (-(M : ℝ)) < A.idealNorm (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) η ∧
      η.R ∈ Y.toFrame.variety ∧ (1 : A.K) ∈ Y.toFrame.F.π η.R ∧ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable Y.toFrame.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) ∧ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStablePrincipalIdeal Y.toFrame Y.toFrame.F.π ∧
      (∀ R ∈ Y.toFrame.variety, R ≤ η.R → (1 : A.K) ∈ Y.toFrame.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates Y.toFrame.F.π η.R R 0 c) ∧ Y.toFrame.CodimLE m ∧ Y.toFrame.ExtendsEquivalenceOnSmallerFrames m 0

def ExistsStableIdealSeeingNearClass {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (w η : A.Point) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) (Y : LocalizationModel A J b M) (Js : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K),
    w ∈ A.F.normalizedTube → η ∈ A.levelSet w → η.R ≠ ⊤ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) → A.IsStableIdeal J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety b → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c b →
    Real.exp (-(M : ℝ)) < A.idealNorm (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) η → η.R ∈ Y.toFrame.variety →
    Y.toFrame.IsStableIdeal Js → (∀ R ∈ Y.toFrame.variety, (1 : A.K) ∈ Y.toFrame.F.π R → (1 : A.K) ∈ Js R) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y.toFrame.variety Js, R ≤ η.R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates Y.toFrame.boundaryIdeal R) →
    ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'

def ExistsLocalizationModelOfModelProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop := ModelPropertiesOverValuation g → ExistsLocalizationModel g
def ExistsStableIdealSeeingNearClassOfModelProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop := ModelPropertiesOverValuation g → ExistsStableIdealSeeingNearClass g

theorem chartsSupport_of_existsGoodBlowupNearHorizontalPoint {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hBad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE) (hY : ExistsLocalizationModel g)
    (hS : ExistsGoodBlowupNearHorizontalPoint g) (hN : ExistsStableIdealSeeingNearClass g) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE := by
  intro A m hcod hsm w hw η hη hne hsst J hJ
  obtain ⟨⟨hξX, hπξ, -⟩, -⟩ := hη.1
  obtain ⟨c, b, hc, hbI, hbS, hbξ, hcut⟩ := hBad A η.R hξX hπξ hne hsst
  obtain ⟨M, Y, hM, h1, h2, h3, h4, h5, h6, h7⟩ := hY A m c w η J b hcod hsm hw hη hne hsst hJ hbI hbS hbξ hcut
  obtain ⟨Js, hJs, hJu, hJsnc⟩ := hS Y.toFrame η.R c m h1 hne h2 h3 h4 hc h5 h6 h7
  exact hN A w η J b M Y Js hw hη hne hsst hJ hbI hbS hM h1 hJs hJu hJsnc

def ChartsAtGaussValuation {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (n : ℕ) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (m : ℕ), A.degreeZeroTrdeg ≤ n → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → ∀ w ∈ A.F.normalizedTube, ∀ η, A.c.IsGaussPoint w η → η ∈ A.levelSet w → η.R = ⊤ →
    ∀ J, A.IsStableIdeal J → ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'

theorem existsBoundingIdealNearClass_of_chartsAtGaussValuation {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hGC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE)
    (hCS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE) (n : ℕ) (hV : ChartsAtGaussValuation g n) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n := by
  intro A m hn hcod hsm w hw J hJ
  obtain ⟨η, hg, hηc, -, -, hηs⟩ := hGC A w hw
  by_cases hne : η.R = ⊤
  · exact hV A m hn hcod hsm w hw η hg hηc hne J hJ
  · exact hCS A m hcod hsm w hw η hηc hne hηs J hJ

structure LocalizationChartProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  modelPropertiesOverValuation : ModelPropertiesOverValuation g
  bad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE
  gauss : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE
  restrict : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE
  resType : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE
  delSt : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE
  noMem : NoChainMembersOfStableMaximalIdeal g
  resF : ExistsFunctionFieldResidueMap g
  minGen : ExistsMinGenOfCut g
  jac : ExistsStableIdealBlowupGoodPrincipal g
  levelT : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsGoodDescentLevel g
  dil : HorizontalDilatation g
  ops : IsStrictlyStableMulAddPow g
  up : ExistsStableIdealOfLevelModel g
  locY : ExistsLocalizationModelOfModelProperties g
  openN : ExistsStableIdealSeeingNearClassOfModelProperties g

theorem chartsWhenGaussPointHasSupport_of_localizationChartProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hr : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (h : LocalizationChartProperties g) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport g.vE :=
  chartsSupport_of_existsGoodBlowupNearHorizontalPoint g h.bad (h.locY h.modelPropertiesOverValuation)
    (existsGoodBlowupNearHorizontalPoint_of_horizontalDilatation g h.noMem h.resF h.minGen h.restrict h.resType h.delSt h.jac (h.levelT hr) h.dil h.ops h.up)
    (h.openN h.modelPropertiesOverValuation)

structure LevelFormProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  exists_resolution_level : EventuallyHorizontalResidueFieldAtLevel g
  generators_level : EventuallyExistsMinGenAtLevel g
  eventually_etaleHorizontalCut : EventuallyEtaleHorizontalCutAtLevel g
  keepCl : EventuallyClosureIdealStrictlyStable g
  ktForm : EventuallyNonemptyResidueFieldForm g
  resForm : EventuallyResidueSpaceEqForm g
  a1Form : EventuallyExistsFormOfBlowupIdeal g
  lgForm : EventuallyLogSmoothVerticalPointsOfForm g
  delForm : EventuallyPrincipalMinorsIdealOnForm g
  invForm : EventuallyDilatationIdealStrictlyStable g
  levelProperties_of_discrete : LevelPropertiesOfDiscrete g
  normT : EventuallyResidueFieldNormalizationFinite g

theorem existsGoodDescentLevel_of_levelFormProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u})
    (hEx : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => IsAdmissibleLevel A L) (h : LevelFormProperties g) : ExistsGoodDescentLevel g :=
  existsGoodDescentLevel_of_eventuallyExistsAdmissibleIdealForm g hd hEx h.exists_resolution_level h.generators_level h.eventually_etaleHorizontalCut h.keepCl (eventuallyExistsAdmissibleIdealForm_of_fieldFormsDirected g hd h.ktForm h.resForm h.a1Form h.lgForm h.delForm h.invForm) h.levelProperties_of_discrete h.normT

def LocalizationChartPropertiesInCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LocalizationChartProperties g

def ChartsAtGaussValuationOfPremises (T : ∀ (kk : Type u) [Field kk], RankOneBase kk → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, ChartsAtGaussValuation g n

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

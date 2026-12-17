import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.SemistableReduction.LocalDominatingModels.LogBlowupPoints
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
universe u

structure LevelChainFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) where
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField j
  c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X
  pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F
  hπ : F.π = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer
  fixes_uniformizer : c.tor.τ L.formUniformizer = C L.formUniformizer ∧ ∀ m ∈ c.M, ∀ i, (m.p i).τ L.formUniformizer = C L.formUniformizer
  unitV : ∀ m ∈ c.M, ∀ R ∈ F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R → ∀ q ∈ m.presAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R L.formUniformizer (Desingularization.SemistableReduction.BallPresentations.composeList [c.tor, q])

noncomputable abbrev LevelChainFrame.toTowerFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L) :
    Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk := ⟨L.formField, B.j, B.F, B.c, B.pp, L.formUniformizer, B.hπ, B.fixes_uniformizer, B.unitV⟩

structure LevelModel {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L)
    (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) : Prop where
  j_eq : B.j = A.j
  st : A.IsStableIdeal s
  gr : ∀ (l : Fin B.j → ℤ) (x : L.formField), x ∈ B.F.G.pc l ↔ L.incl x ∈ A.F.G.pc (fun a => l (Fin.cast j_eq.symm a))
  tor : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L A.c.tor B.c.tor
  sp : ∃ (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField), sp.IsLogRegularOffSpecialFiber ∧ Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰 ∧ Desingularization.LogRegularModels.IsCosupportedIn sp.𝒳 𝔰 L.uniformizerIdeal ∧
    Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s 𝔰 ∧ B.F.X = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰
  lifts : List.Forall₂ (fun (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety) (m' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily B.F.X) => ∀ S ∈ B.F.X, ∀ R₀ ∈ A.variety,
    Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) → (∀ p' ∈ m'.presAt S, ∃ p ∈ m.presentationsAt R₀, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') ∧ ∀ p ∈ m.presentationsAt R₀, ∃ p' ∈ m'.presAt S, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p')
    A.c.M B.c.M

def valuationCenter {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) (S : Subalgebra kk L.formField) : Prop :=
  S ≤ L.comapSubalgebra z.R ∧ ∀ f ∈ S, z.v (L.incl f) ≤ 1 ∧ (z.v (L.incl f) < 1 ↔ ¬ Desingularization.LogRegularModels.IsUnitIn S f)

def ExistsLevelModel {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∃ B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L, Desingularization.SemistableReduction.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K))

def LevelModelPointsCorrespond {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.LevelSubrings.LevelModel A L B s →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S)) ∧
    (∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S)) ∧
    (∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∃ R₀ ∈ A.variety, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₀ ∧ Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀)) ∧
    ∀ z ∈ A.F.normalizedTube, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, z.HasCenter R → ∃ S ∈ B.F.X, Desingularization.SemistableReduction.LevelSubrings.valuationCenter L z S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S)

def VerticalSncPointsGoodOrSemistable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S →
    (Desingularization.SemistableReduction.LevelSubrings.HasMultiplicityOneCoord L.formUniformizer S → ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R) ∧
    (Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S → L.baseChangeLocalization S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal (L.baseChangeLocalization S) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → R = L.baseChangeLocalization S)

def StableIdealNormFormula {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.LevelSubrings.LevelModel A L B s →
    ∀ I : Desingularization.LogRegularModels.IdealSheaf kk L.formField, B.toTowerFrame.IsStableIdeal I →
    ∃ (s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (d : ℕ) (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (𝔰' : Desingularization.LogRegularModels.IdealSheaf kk L.formField), A.IsStableIdeal s' ∧ sp.IsLogRegularOffSpecialFiber ∧ Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰' ∧
      Desingularization.LogRegularModels.IsCosupportedIn sp.𝒳 𝔰' L.uniformizerIdeal ∧ Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp s' 𝔰' ∧ Desingularization.LogRegularModels.normalizedBlowup B.F.X I = Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰' ∧
      ∀ z ∈ A.F.normalizedTube, ∀ S ∈ B.F.X, Desingularization.SemistableReduction.LevelSubrings.valuationCenter L z S → ∀ t : ℝ, (∀ f ∈ I S, z.v (L.incl f) ≤ t) → (∃ f ∈ I S, z.v (L.incl f) = t) →
        A.idealNorm s' z = t * A.idealNorm s z ^ d

def LocalizationIsLevelModel {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.LevelSubrings.LevelModel A L B s →
    ∀ (I : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F')
      (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) (fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' L.formUniformizer) (uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' L.formUniformizer),
      Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I → F'.X = Desingularization.LogRegularModels.normalizedBlowup B.F.X I →
      ∃ s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K, Desingularization.SemistableReduction.LevelSubrings.LevelModel A L ⟨B.j, F', c', pp, hπ, fx, uv⟩ s'

end Desingularization.SemistableReduction.LevelSubrings

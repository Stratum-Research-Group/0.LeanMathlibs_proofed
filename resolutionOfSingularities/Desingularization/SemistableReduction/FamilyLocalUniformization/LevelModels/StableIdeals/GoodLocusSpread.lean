import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelRefinementInput {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) : Prop where
  m0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B₀ (fun R => (R : Set A.K))
  st : A.IsStableIdeal φ₁
  gd : ∀ R ∈ A.variety, (1 : A.K) ∈ φ₁ R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R
  ref : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSemistableRefinement A L 𝔨

structure GoodLocusSpread {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)) : Prop where
  hor : sG.IsLogRegularOffSpecialFiber
  op : Desingularization.LogRegularModels.IsOpenSubspace sG.𝒳 B₀.F.X
  inv : B₀.F.G.IsCoveredByInvariantCharts sG.𝒳
  full : ∀ S ∈ B₀.F.X, Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → S ∈ sG.𝒳
  back : ∀ R ∈ A.variety, L.comapSubalgebra R ∈ sG.𝒳 → R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A

structure LevelFormIdeal {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K}
    (sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)) (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Prop where
  idl : Desingularization.LogRegularModels.IsCoherentIdeal sG.𝒳 𝔍
  cos : Desingularization.LogRegularModels.IsCosupportedIn sG.𝒳 𝔍 L.uniformizerIdeal
  dn : _root_.Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sG 𝔨 𝔍
  mono : ∀ S ∈ sG.𝒳, Desingularization.LogRegularModels.IsMonomialIdeal L.uniformizerIdeal 𝔍 S

structure GoodUnitLocus {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (W : Desingularization.LogRegularModels.Model kk L.formField) (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Prop where
  up : ∀ S ∈ W, ∀ R₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) → (1 : L.formField) ∈ φ S
  dn : ∀ S ∈ W, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → (1 : L.formField) ∈ φ S →
    ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R

def VerticalOverGoodIsLevelForm {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (W : Desingularization.LogRegularModels.Model kk L.formField) : Prop :=
  ∀ S ∈ W, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∀ R₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) →
    ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R

theorem GoodUnitLocus.verticalOverGoodIsLevelForm {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K}
    {W : Desingularization.LogRegularModels.Model kk L.formField} {φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 W φ) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalOverGoodIsLevelForm A L 𝔨 W :=
  fun S hS hv R₀ hR₀ hd => h.dn S hS hv (h.up S hS R₀ hR₀ hd)

def ExistsLevelLocalizedChainSameTorus (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal I →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' ∧ F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ ∧
      F'.X = Desingularization.LogRegularModels.normalizedBlowup B.space I ∧ Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I ∧ c'.tor = B.c.tor

def ExistsGoodLocusSpread {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨 →
    ∃ sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG

def ExistsLevelFormIdeal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨 →
    ∀ sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG → ∃ 𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormIdeal sG 𝔨 𝔍

def ExistsStableIdealCuttingGoodSpread {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨 →
    ∀ sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG →
      ∃ φ₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField, B₀.toTowerFrame.IsStableIdeal φ₀ ∧ ∀ S ∈ B₀.F.X, (1 : L.formField) ∈ φ₀ S ↔ S ∈ sG.𝒳

def ExistsCloseUpBlowupWithGoodUnitLocus {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  _root_.Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfSpaceIsOfLevel.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelLocalizedChainSameTorus kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialCloseUpStable kk →
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨 →
    ∀ (sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)) (𝔍 φ₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormIdeal sG 𝔨 𝔍 → B₀.toTowerFrame.IsStableIdeal φ₀ →
      (∀ S ∈ B₀.F.X, (1 : L.formField) ∈ φ₀ S ↔ S ∈ sG.𝒳) →
      ∃ (I₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField B₀.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' ∧
        F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' L.formUniformizer ∧ F'.X = Desingularization.LogRegularModels.normalizedBlowup B₀.F.X I₀ ∧ Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B₀.F F' B₀.c c' I₀ ∧ c'.tor = B₀.c.tor ∧
        c'.IsStable F'.X (Desingularization.LogRegularModels.pullback B₀.F.X φ₀) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 F'.X (Desingularization.LogRegularModels.pullback B₀.F.X φ₀) ∧
        ∀ S ∈ F'.X, (1 : L.formField) ∈ Desingularization.LogRegularModels.pullback B₀.F.X φ₀ S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S

def UnitRadiusOfVerticalOverGood {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g →
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSemistableRefinement A L 𝔨 →
    ∀ (I : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X), F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer → _root_.Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' L.formUniformizer →
      F'.X = Desingularization.LogRegularModels.normalizedBlowup B.F.X I → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I → c'.tor = B.c.tor → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalOverGoodIsLevelForm A L 𝔨 F'.X → _root_.Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' L.formUniformizer

def ExistsPrincipalBlowupSetting (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal φ → (∀ S ∈ B.space, (1 : B.K) ∈ φ S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt B.ϖ S) →
    ∃ (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (𝔢 : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal 𝔢 ∧ (∀ S ∈ B.space, (1 : B.K) ∈ φ S → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt 𝔢 S) ∧
      ∀ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F') (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ)
        (fx : _root_.Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ) (uv : _root_.Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ), F'.X = Desingularization.LogRegularModels.normalizedBlowup B.space 𝔢 → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' 𝔢 →
        Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.SncBoundaryPrincipalSetting (_root_.Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun l => Desingularization.LogRegularModels.pullback B.space (E l)) ∧
        ∀ R ∈ F'.X, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt B.ϖ R

def GoodUnitLocusBlowupOfPrincipal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (φ 𝔢 : Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    B.toTowerFrame.IsStableIdeal φ → B.toTowerFrame.IsStableIdeal 𝔢 → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 B.F.X φ → (∀ S ∈ B.F.X, (1 : L.formField) ∈ φ S → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt 𝔢 S) →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 (Desingularization.LogRegularModels.normalizedBlowup B.F.X 𝔢) (Desingularization.LogRegularModels.pullback B.F.X φ)

def GoodBelowOfUnitRadius {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g →
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → ∀ m ∈ B.c.M, ∀ q ∈ m.presAt S, Desingularization.LogRegularModels.IsUnitIn S q.T →
      ∃ R₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀)

def GoodUpOfGoodUnitLocus {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSemistableRefinement A L 𝔨 → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 B.F.X φ → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ValuedGroundHypotheses A L B φ

theorem existsLevelModelWithGoodSetOfPremises_of_goodUpOfGoodUnitLocus {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hNL : _root_.Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfSpaceIsOfLevel.{u}) (hlt : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelLocalizedChainSameTorus kk)
    (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodLocusSpread g) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFormIdeal g) (h7 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableIdealCuttingGoodSpread g) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCloseUpBlowupWithGoodUnitLocus g) (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitRadiusOfVerticalOverGood g) (h5 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsPrincipalBlowupSetting kk) (h3b : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocusBlowupOfPrincipal g) (h8 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodBelowOfUnitRadius g)
    (h6 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUpOfGoodUnitLocus g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g := by
  intro hpts _ hloc _ _ hm A L B₀ φ₁ 𝔨 hB₀ hφ hφg hRef
  have hin : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨 := ⟨hB₀, hφ, hφg, hRef⟩
  obtain ⟨sG, hsG⟩ := h1 A L B₀ φ₁ 𝔨 hin
  obtain ⟨𝔍, h𝔍⟩ := h2 A L B₀ φ₁ 𝔨 hin sG hsG
  obtain ⟨φ₀, hφ₀, hφ₀G⟩ := h7 A L B₀ φ₁ 𝔨 hin sG hsG
  obtain ⟨I₀, F', c', pp, hπ, fx, hX, hIL, htor, hst, hG, hss⟩ :=
    h3 hNL hlt hm A L B₀ φ₁ 𝔨 hin sG 𝔍 φ₀ hsG h𝔍 hφ₀ hφ₀G
  have uv : _root_.Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' L.formUniformizer := h4 hpts A L B₀ _ 𝔨 hB₀ hRef I₀ F' c' hπ fx hX hIL htor hG.verticalOverGoodIsLevelForm
  obtain ⟨s0, hM0⟩ := hloc A L B₀ _ hB₀ I₀ F' c' pp hπ fx uv hIL hX
  obtain ⟨N, E, 𝔢, h𝔢, h𝔢G, hset⟩ :=
    h5 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame.toTowerFrame ⟨B₀.j, F', c', pp, hπ, fx, uv⟩) (Desingularization.LogRegularModels.pullback B₀.F.X φ₀) hst hss
  obtain ⟨F'', c'', pp', hπ', fx', hX', hIL', htor'⟩ := hlt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame.toTowerFrame ⟨B₀.j, F', c', pp, hπ, fx, uv⟩) 𝔢 h𝔢
  have hG' := h3b A L ⟨B₀.j, F', c', pp, hπ, fx, uv⟩ s0 𝔨 (Desingularization.LogRegularModels.pullback B₀.F.X φ₀) 𝔢 hM0 hst h𝔢 hG h𝔢G
  have hG'' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocus A L 𝔨 F''.X (Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback B₀.F.X φ₀)) := by
    rw [hX']; exact hG'
  have uv' : _root_.Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c'' L.formUniformizer :=
    h4 hpts A L ⟨B₀.j, F', c', pp, hπ, fx, uv⟩ s0 𝔨 hM0 hRef 𝔢 F'' c'' hπ' fx' hX' hIL' htor' hG''.verticalOverGoodIsLevelForm
  obtain ⟨s1, hM1⟩ := hloc A L ⟨B₀.j, F', c', pp, hπ, fx, uv⟩ s0 hM0 𝔢 F'' c'' pp' hπ' fx' uv' hIL' hX'
  obtain ⟨hS, hss'⟩ := hset F'' c'' pp' hπ' fx' uv' hX' hIL'
  refine ⟨⟨B₀.j, F'', c'', pp', hπ', fx', uv'⟩, s1, Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback B₀.F.X φ₀), N,
    fun l => Desingularization.LogRegularModels.pullback F'.X (E l), hM1, ⟨hS, hss', ?_⟩, h6 A L _ s1 𝔨 _ hM1 hRef hG''⟩
  intro R hR hv m hm' q hq hu
  obtain ⟨R₀, hR₀, hd⟩ := h8 hpts A L _ s1 hM1 R hR hv m hm' q hq hu
  exact hG''.up R hR R₀ hR₀ hd

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

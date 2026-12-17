import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StrictSemistableHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def goodLocusOfFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE A.K :=
  {R ∈ A.variety | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R}

def GoodIndependentOfUniformizer {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K) R

def GoodLocusIsVariety {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g A.K ∧ Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)

def ExistsStableIdealOfGoodLocus {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, ∃ φ, A.IsStableIdeal φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R

structure GoodLocusSemistableRefinement {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) : Prop where
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨
  cos : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨 (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K)
  var : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨)
  mono : ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K) 𝔨 R
  lmono : ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, 𝔨 R = L.spanImage R {m | L.incl m ∈ 𝔨 R ∧ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R)}
  lev : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨 ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨)
  ss : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer (L.comapSubalgebra R)

def ExistsLevelModelWithGoodSet {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B₀ (fun R => (R : Set A.K)) → A.IsStableIdeal φ₁ → (∀ R ∈ A.variety, (1 : A.K) ∈ φ₁ R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSemistableRefinement A L 𝔨 →
    ∃ (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk L.formField),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B.toTowerFrame φ E ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ValuedGroundHypotheses A L B φ

def ExistsLevelLocalizedChain (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal I →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' ∧ F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ ∧
      F'.X = Desingularization.LogRegularModels.normalizedBlowup B.space I ∧ Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I

def MonomialCloseUpStable (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (V : Desingularization.LogRegularModels.Model kk B.K) (J : Desingularization.LogRegularModels.IdealSheaf kk B.K), Desingularization.LogRegularModels.IsOpenSubspace V B.space → B.F.G.IsCoveredByInvariantCharts V → V.Nonempty →
    Desingularization.LogRegularModels.IsCoherentIdeal V J → Desingularization.LogRegularModels.IsCosupportedIn V J B.F.π → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal B.F.π J R) →
    B.IsStableIdeal (Desingularization.LogRegularModels.extendByClosure V J) ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (Desingularization.LogRegularModels.extendByClosure V J)

def ExistsLevelModelWithGoodSetOfPremises {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelLocalizedChain kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialCloseUpStable kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSet g

theorem levelModelExistsOfLinks_of_existsLevelModelWithGoodSetOfPremises {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hloc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableIdealOfGoodLocus g) (hgc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodIndependentOfUniformizer g) (hgv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusIsVariety g) (hl : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelLocalizedChain kk) (hm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialCloseUpStable kk) (hb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelExistsOfLinks g := by
  intro hex hpts hnorm hloc' hr hg A
  obtain ⟨φ₁, hφ, hφg⟩ := hloc A
  obtain ⟨hF, hne, hV⟩ := hgv A
  obtain ⟨L₀, hL₀⟩ := hex A hne
  obtain ⟨_, L, 𝔨, ha, _, hc, hd, hlm, he, hf⟩ := hg 1 (fun _ => A.K) (fun _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) (fun _ => hF) (fun _ => hV)
    (fun _ R hR => (hgc A R hR.1).1 hR.2) (fun _ => L₀)
  obtain ⟨B₀, hB₀⟩ := hL₀ (L 0) (ha 0)
  exact ⟨L 0, hb hpts hnorm hloc' hr hl hm A (L 0) B₀ φ₁ (𝔨 0) hB₀ hφ hφg
    ⟨(hc 0).1, (hc 0).2.1, (hc 0).2.2, hd 0, hlm 0, he 0, hf 0⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

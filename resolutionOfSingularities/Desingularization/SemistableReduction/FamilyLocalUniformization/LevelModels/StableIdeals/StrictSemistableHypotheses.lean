import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModel
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def HasStableIdealNearGoodCenters {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk) : Prop :=
  ∃ s, A.IsStableIdeal s ∧ ∀ z ∈ A.F.normalizedTube, (∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R) →
    A.EquivalentAt s A.unitIdeal z ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt s A.unitIdeal) z

def StrictSemistableOfStableGoodIdeal {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : Prop :=
  (∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasStableIdealNearGoodCenters A) → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames vk

structure ValuedGroundHypotheses {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Prop where
  inG : ∀ z ∈ A.F.normalizedTube, (∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R) → ∀ S ∈ B.F.X, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S → (1 : L.formField) ∈ φ S
  lb : ∃ V', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogBlowup A.boundaryIdeal {R ∈ A.variety | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R} V' ∧
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → (1 : L.formField) ∈ φ S → L.baseChangeLocalization S ∈ V'

def LevelModelExists {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, ∃ (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (N : ℕ)
    (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B.toTowerFrame φ E ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ValuedGroundHypotheses A L B φ

def StableGoodIdealOfSncModel {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (φ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (N : ℕ)
    (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk L.formField) (I : Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s → _root_.Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B.toTowerFrame φ E → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ValuedGroundHypotheses A L B φ →
    B.toTowerFrame.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B.toTowerFrame φ I →
    (∀ ξ r, 0 < r → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B.toTowerFrame φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.toTowerFrame.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.toTowerFrame.piIdeal R) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasStableIdealNearGoodCenters A

def LevelModelExistsOfLinks {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModel g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelExists g

def StableGoodIdealOfSncModelOfLinks {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g → _root_.Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk → _root_.Desingularization.SemistableReduction.LevelSubrings.StrataFinite kk → _root_.Desingularization.SemistableReduction.LevelSubrings.StratumClosureCut kk → _root_.Desingularization.SemistableReduction.LevelSubrings.MultiplicityOneBelowStratum kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableGoodIdealOfSncModel g

structure LevelTowerProperties {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop where
  ex : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModel g
  pts : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g
  g2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g
  norm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g
  loc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g

structure StrataProperties (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop where
  fr : _root_.Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk
  strata : _root_.Desingularization.SemistableReduction.LevelSubrings.StrataFinite kk
  cut : _root_.Desingularization.SemistableReduction.LevelSubrings.StratumClosureCut kk
  mult : _root_.Desingularization.SemistableReduction.LevelSubrings.MultiplicityOneBelowStratum kk

theorem strictResolution_of_strictInduction {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE) (hg : Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g) (hLevelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g) (hs2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrataProperties kk) (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfStableGoodIdeal g.vE) (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelExistsOfLinks g) (h23 : _root_.Desingularization.SemistableReduction.LevelSubrings.SncBelowStrataExists kk)
    (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableGoodIdealOfSncModelOfLinks g) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE := by
  refine h0 fun A => ?_
  obtain ⟨L, B, s, φ, N, E, hM, hG, hU⟩ := h1 hLevelTowerProperties.ex hLevelTowerProperties.pts hLevelTowerProperties.norm hLevelTowerProperties.loc hr hg A
  obtain ⟨I, hI, hiso, hsnc⟩ := h23 B.toTowerFrame φ N E hG
  exact h4 hLevelTowerProperties.pts hLevelTowerProperties.g2 hLevelTowerProperties.norm hLevelTowerProperties.loc hs2.fr hs2.strata hs2.cut hs2.mult A L B s φ N E I hM hG hU hI hiso hsnc

def StrictSemistableOfAlgClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE

def LevelTowerPropertiesOfAlgClosed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

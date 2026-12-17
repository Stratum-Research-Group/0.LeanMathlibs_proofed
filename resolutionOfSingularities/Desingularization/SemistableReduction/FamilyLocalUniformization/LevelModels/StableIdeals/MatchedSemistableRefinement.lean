import Desingularization.SemistableReduction.LevelModels.StableIdeals.DilatationRankZero
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StrictSemistableHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

def LevelFormEqSpanOfLE : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L₁ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K), L₁ ≤ L →
    ∀ x : K, x ∈ Set.range L.incl ↔ ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L₁.formField), (∀ i, c i ∈ L.E) ∧
      x = ∑ i, algebraMap g.Eb K (c i) * L₁.incl (f i)

def FrameHasLevelForm {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop := ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K)

def ChainFamiliesEmptyOfHorizontal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → A.c.M = []

def ResidueFieldIsFunctionField {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ →
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra g.Eb K') (ρ : ξ →ₐ[g.vE.integer] K'), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ ∧ Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K'

def ExistsMinimalGenerators {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ ξ 0 c →
    ∃ y : Fin c → A.K, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y

structure ResidueFrameData {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) where
  K' : Type u
  [instField : Field K']
  [instAlgebra : Algebra g.Eb K']
  ρ : ξ →ₐ[g.vE.integer] K'
  F' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K' A.j
  c' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F' F'.X
  pp : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F'
  y : Fin c → A.K
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsClosureRestriction A.F F' A.c c' ρ A.F.π
  ff : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K'
  gen : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y
attribute [instance] ResidueFrameData.instField ResidueFrameData.instAlgebra

abbrev ResidueFrameData.toUniformizerFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE := ⟨D.K', A.j, D.F', D.c', D.pp⟩

noncomputable abbrev ResidueFrameData.jacobianColonIdeal {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K' := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal A.variety D.ρ D.y

def ExistsGoodBlowupPrincipal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K), B.ExtendsEquivalenceOnSector → B.IsStableIdeal J' →
    ∃ a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K, B.IsStableIdeal a₁ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g B.K) R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.variety J') R

def IsMatchedLevel {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) {ξ : Subalgebra g.vE.integer K} (ρ : ξ →ₐ[g.vE.integer] ResField) : Prop :=
  LT.E = L.E ∧ LT.ϖ = L.ϖ ∧ ∀ z : ResField, z ∈ Set.range LT.incl ↔ ∃ y : L.comapSubalgebra ξ, ρ (L.comapSubalgebraHom ξ y) = z

structure ResidueRefinement {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c)
    (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') : Prop where
  q : D.F'.IsAdmissibleIdeal D.F'.X a
  cos : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn D.F'.X a (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g D.K')
  var : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a)
  levX : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT D.F'.X
  levI : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn LT D.F'.X a
  levN : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a)
  ss : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver LT R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt LT.formUniformizer (LT.comapSubalgebra R)

def ExistsMatchedSemistableRefinement {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (a₁ J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'),
    A.c.M = [] → D.toUniformizerFrame.IsStableIdeal a₁ → D.toUniformizerFrame.IsStableIdeal J' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g D.K') R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X J') R) →
    ∀ L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K, ∃ (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), L₁ ≤ L ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueRefinement D LT a ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X J') R

def ExistsMatchedSemistableRefinementOfPremises {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.LevelSubrings.ExistsFormOfResidueField.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormEqSpanOfLE.{u} → Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u} → _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyExistsIdealForm.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinement g

def EventuallyLevelCutByParameters {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), A.c.M = [] → ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → 0 < c → (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∃ (c' : ℕ) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L), 0 < c' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) ∧
      ∀ R ∈ B.F.X, R ≤ L.comapSubalgebra ξ → Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary B.F.π (L.comapSubalgebra ξ) R 0 c'

def EventuallyLevelCutOfJacobian {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModel g → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutByParameters g

def DilatationDescent {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K')
    (a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') (c' : ℕ) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L),
    A.c.M = [] → 0 < c' → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → (∀ R ∈ B.F.X, R ≤ L.comapSubalgebra ξ → Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary B.F.π (L.comapSubalgebra ξ) R 0 c') →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueRefinement D LT a →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianColonIdeal) R) →
    ∃ (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) (ys : Fin c' → L.formField) (as : Desingularization.LogRegularModels.IdealSheaf kk LT.formField) (t' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk LT.formField) (hϖ : L.formUniformizer ∈ L.comapSubalgebra ξ),
      B.c.M = [] ∧ L.comapSubalgebra ξ ∈ B.F.X ∧ Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra ξ) L.formUniformizer ∧ Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs ∧
      Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ)) ∧ Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (L.comapSubalgebra ξ) ys ∧
      Desingularization.SemistableReduction.BallPresentations.Induces (L.comapSubalgebra ξ) ρs B.c.tor t' ∧ Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) as ∧ Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) as (Desingularization.SemistableReduction.Cubes.principalIdeal (ρs ⟨L.formUniformizer, hϖ⟩)) ∧
      (∀ R' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs t'.τ (as R')) ∧
      ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) as, Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (ρs ⟨L.formUniformizer, hϖ⟩) T ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys)) T

def DilatationDescentOfPremise {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilatationDescent g

def ExistsSncBlowupOfLevelSemistable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (J : Desingularization.LogRegularModels.IdealSheaf kk L.formField),
    A.c.M = [] → ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → B.toTowerFrame.IsStableIdeal J → (∀ R ∈ B.F.X, Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → (1 : L.formField) ∈ J R) →
    (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.F.X J, R ≤ L.comapSubalgebra ξ → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer R) →
    ∃ J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K, A.IsStableIdeal J' ∧ (∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ J' R) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J', R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal R

def LevelHypothesesImplySncBlowup {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModelPointsCorrespond g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VerticalSncPointsGoodOrSemistable g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalizationIsLevelModel g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSncBlowupOfLevelSemistable g

def SemistableBelowHorizontalRankZero {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c m : ℕ), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStablePrincipalIdeal A A.F.π → 0 < c →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 →
    ∃ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K, A.IsStableIdeal J ∧ (∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ J R) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J, R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal R

theorem chartLemma_of_jacobianStep_refine_descent {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutByParameters g) (hNo : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChainFamiliesEmptyOfHorizontal g) (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFieldIsFunctionField g) (hMG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMinimalGenerators g)
    (hRE : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE) (hExtendsOnSector : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE) (hDS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE)
    (hJS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodBlowupPrincipal g) (hRef : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinement g) (hDe : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilatationDescent g) (hDil : Desingularization.SemistableReduction.LevelSubrings.SemistableDilatationRankZero kk) (hUp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSncBlowupOfLevelSemistable g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableBelowHorizontalRankZero g := by
  intro A ξ c m hξ hne hπξ hsst hπ hc hcut hcod hsm
  have hM := hNo A ξ hξ hne hπξ hsst
  obtain ⟨K', _, _, ρ, hρ, hff⟩ := hRF A ξ hξ hπξ
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ 0 c hξ hρ hsst hπξ hcut
    (fun R _ m hm => by rw [hM] at hm; cases hm) hM
  obtain ⟨y, hy⟩ := hMG A ξ c hξ hπξ (hcut ξ hξ le_rfl hπξ)
  let D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c := ⟨K', ρ, F', c', pp, y, hres, hff, hy⟩
  have hE : D.toUniformizerFrame.ExtendsEquivalenceOnSector := hExtendsOnSector A K' F' c' pp ξ ρ A.F.π 0 c m 0 hres A.F.idl hπξ hcut (by omega) hcod hsm
  have hΔ : D.toUniformizerFrame.IsStableIdeal D.jacobianColonIdeal := (hDS A K' F' c' ξ ρ A.F.π c y hres A.F.idl hsst hy hcut).1
  obtain ⟨a₁, ha₁, hv₁, hg₁⟩ := hJS D.toUniformizerFrame D.jacobianColonIdeal hE hΔ
  obtain ⟨L₁, hL₁⟩ := hCL A ξ c hM hξ hne hπξ hsst hc hcut
  obtain ⟨L, LT, a, hLL, hmat, hout, hpr⟩ := hRef A ξ c D a₁ D.jacobianColonIdeal hM ha₁ hΔ hv₁ hg₁ L₁
  obtain ⟨c', B, hc', hB, h6⟩ := hL₁ L hLL
  obtain ⟨ρs, ys, as, t', hϖ, hBM, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11⟩ :=
    hDe A ξ c D L LT a c' B hM hc' hne hπξ hsst hcut hB h6 hmat hout hpr
  obtain ⟨J, hJ, hJu, hJs⟩ := hDil B.toTowerFrame (L.comapSubalgebra ξ) c' LT.formField ρs ys as t' hϖ hBM h1 h2 hc' h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact hUp A ξ c L B J hM hξ hπξ hcut hB hJ hJu hJs

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

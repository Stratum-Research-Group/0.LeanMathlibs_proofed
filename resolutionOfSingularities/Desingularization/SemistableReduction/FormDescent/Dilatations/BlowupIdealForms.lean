import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutUniversal
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

def NoChainMembersOfStableMaximalIdeal {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → A.c.M = []

def ExistsFunctionFieldResidueMap {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ →
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra g.Eb K') (ρ : ξ →ₐ[g.vE.integer] K'), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ ∧ IsFunctionField g K'

def ExistsMinGenOfCut {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ ξ 0 c →
    ∃ y : Fin c → A.K, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y

structure NormalizedResidueFrame {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) where
  K' : Type u
  [instFieldResidueField : Field K']
  [instAlgebraValuedFieldResidueField : Algebra g.Eb K']
  ρ : ξ →ₐ[g.vE.integer] K'
  F' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K' A.j
  c' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F' F'.X
  pp : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F'
  y : Fin c → A.K
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsClosureRestriction A.F F' A.c c' ρ A.F.π
  ff : IsFunctionField g K'
  gen : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y
attribute [instance] NormalizedResidueFrame.instFieldResidueField NormalizedResidueFrame.instAlgebraValuedFieldResidueField

abbrev NormalizedResidueFrame.toFrame {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE := ⟨D.K', A.j, D.F', D.c', D.pp⟩

noncomputable abbrev NormalizedResidueFrame.jacobianIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K' := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal A.variety D.ρ D.y

def ExistsStableIdealBlowupGoodPrincipal {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K), B.ExtendsEquivalenceOnSector → B.IsStableIdeal J' →
    ∃ a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K, B.IsStableIdeal a₁ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup B.variety a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g B.K) R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.variety J') R

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

noncomputable def uniformizerIdeal (L₀ : DiscreteSubfieldOver g B) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation Ks :=
  fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap L₀.E Ks L₀.subfieldUniformizer}

def IsLogSmoothAt (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks) (S : Subalgebra L₀.valuation.integer Ks) : Prop :=
  ∃ A', (∃ (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (m = 0 → r = 0) ∧
      (∃ h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) ≤ A',
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) A' h) ∧
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L₀.E) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) ∧
    S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ X'

noncomputable def pullbackIntegralClosureIdeal (L₀ : DiscreteSubfieldOver g B) {Ks KT : Type u} [Field Ks] [Algebra L₀.E Ks] [Field KT] [Algebra L₀.E KT] (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks)
    {ξ : Subalgebra L₀.valuation.integer Ks} (ρ : ξ →ₐ[L₀.valuation.integer] KT) (𝔞 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation KT) (s₀ d : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation Ks :=
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.preimageIdeal Y ρ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ KT) s₀) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow 𝔞 d)))

noncomputable def dilatationIdeal (L₀ : DiscreteSubfieldOver g B) {Ks KT : Type u} [Field Ks] [Algebra L₀.E Ks] [Field KT] [Algebra L₀.E KT] (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks)
    {ξ : Subalgebra L₀.valuation.integer Ks} (ρ : ξ →ₐ[L₀.valuation.integer] KT) (𝔞 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation KT) (s₀ d e : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation Ks :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s₀ d)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s₀ d) e) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (pullbackIntegralClosureIdeal L₀ Y ρ 𝔞 s₀ d) (3 * e)))
end

def HorizontalDilatation {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks KT : Type u) [Field Ks] [Algebra L₀.E Ks] [Field KT] [Algebra L₀.E KT] (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks)
    (ξ : Subalgebra L₀.valuation.integer Ks) (c : ℕ) (ρ : ξ →ₐ[L₀.valuation.integer] KT) (y : Fin c → Ks) (𝔞 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation KT),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety Y → ξ ∈ Y → ξ ≠ ⊤ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap L₀.E Ks L₀.subfieldUniformizer) → 0 < c → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y →
    (∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap L₀.E Ks L₀.subfieldUniformizer) → IsLogSmoothAt L₀ Y R) →
    (∀ R ∈ Y, R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap L₀.E Ks L₀.subfieldUniformizer) → Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ Ks) Y ξ R c) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ) 𝔞 → (∃ n : ℕ, ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ, algebraMap L₀.E KT L₀.subfieldUniformizer ^ n ∈ 𝔞 T) →
    (∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ) 𝔞, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal Y ρ y)) T) →
    (∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ) 𝔞, algebraMap L₀.E KT L₀.subfieldUniformizer ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn T → IsLogSmoothAt L₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace Y ρ) 𝔞) T) →
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation Ks → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc Ks) →
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation KT → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc KT) →
    ∃ s₀ d e : ℕ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y (dilatationIdeal L₀ Y ρ 𝔞 s₀ d e) ∧ (∃ n : ℕ, ∀ S ∈ Y, algebraMap L₀.E Ks L₀.subfieldUniformizer ^ n ∈ dilatationIdeal L₀ Y ρ 𝔞 s₀ d e S) ∧
      (∀ S ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap L₀.E Ks L₀.subfieldUniformizer) → (1 : Ks) ∈ dilatationIdeal L₀ Y ρ 𝔞 s₀ d e S) ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 s₀ d e), R' ≤ ξ → IsLogSmoothAt L₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y (dilatationIdeal L₀ Y ρ 𝔞 s₀ d e)) R'

structure LevelDescentData {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (L : FunctionFieldForm g A.K) where
  ok : IsAdmissibleLevel A L
  KT : Type u
  [instFieldResidueField : Field KT]
  [instAlgebraSubfieldResidueField : Algebra L.E KT]
  ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] KT
  ys : Fin c → L.FormField
  as : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation KT
  ne : L.restrictSubalgebra ξ ≠ ⊤
  hor : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra ξ) L.uniformizerForm
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs
  gen : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys
  cut : ∀ R ∈ L.formSpace A.variety, R ≤ L.restrictSubalgebra ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R L.uniformizerForm → Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt L.uniformizerIdeal (L.formSpace A.variety) (L.restrictSubalgebra ξ) R c
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as
  pow : ∃ n : ℕ, ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs, algebraMap L.E KT L.subfieldUniformizer ^ n ∈ as T
  prin : ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as,
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) ρs ys)) T
  lg : ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as, algebraMap L.E KT L.subfieldUniformizer ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn T →
    IsLogSmoothAt L.toDiscreteSubfieldOver (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as) T
  keepCl : IsStrictlyStable A L (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ))
  keepJ0 : ∀ s₀ d : ℕ, IsStrictlyStable A L (L.formSpace A.variety) (pullbackIntegralClosureIdeal L.toDiscreteSubfieldOver (L.formSpace A.variety) ρs as s₀ d)
  nfS : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation L.FormField
  nftS : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation (RatFunc L.FormField)
  nfT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation KT
  nftT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation (RatFunc KT)
attribute [instance] LevelDescentData.instFieldResidueField LevelDescentData.instAlgebraSubfieldResidueField

def ExistsGoodDescentLevel {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'),
    A.c.M = [] → ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → 0 < c →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    D.toFrame.IsStableIdeal a₁ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g D.K') R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianIdeal) R) →
    ∃ L : FunctionFieldForm g A.K, Nonempty (LevelDescentData A ξ c L)

structure LevelResidueField {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (L : FunctionFieldForm g A.K) where
  KT : Type u
  [instFieldResidueField : Field KT]
  [instAlgebraSubfieldResidueField : Algebra L.E KT]
  ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] KT
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs
attribute [instance] LevelResidueField.instFieldResidueField LevelResidueField.instAlgebraSubfieldResidueField

def EventuallyHorizontalResidueFieldAtLevel {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => Nonempty (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) ∧ L.restrictSubalgebra ξ ≠ ⊤ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra ξ) L.uniformizerForm

def EventuallyExistsMinGenAtLevel {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (y : Fin c → A.K), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∃ ys : Fin c → L.FormField, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys

def EventuallyClosureIdealStrictlyStable {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), A.c.M = [] → ξ ∈ A.variety → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) →
    EventuallyLarge fun L : FunctionFieldForm g A.K => IsStrictlyStable A L (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ))

def EventuallyExistsAdmissibleIdealForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'),
    A.c.M = [] → ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → 0 < c →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    D.toFrame.IsStableIdeal a₁ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁) →
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g D.K') R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianIdeal) R) →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (ys : Fin c → L.FormField), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys →
      ∃ as : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation Rd.KT, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) as ∧
        (∃ n : ℕ, ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs, algebraMap L.E Rd.KT L.subfieldUniformizer ^ n ∈ as T) ∧
        (∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) as,
          Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys)) T) ∧
        (∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) as, algebraMap L.E Rd.KT L.subfieldUniformizer ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn T →
          IsLogSmoothAt L.toDiscreteSubfieldOver (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) as) T) ∧
        ∀ s₀ d : ℕ, IsStrictlyStable A L (L.formSpace A.variety) (pullbackIntegralClosureIdeal L.toDiscreteSubfieldOver (L.formSpace A.variety) Rd.ρs as s₀ d)

structure ResidueFieldForm {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c) (L : FunctionFieldForm g A.K)
    (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) where
  ι : Rd.KT →+* D.K'
  tie : ∀ x : L.restrictSubalgebra ξ, ι (Rd.ρs x) = D.ρ (L.restrictSubalgebraHom ξ x)
  compat : ∀ e : L.E, ι (algebraMap L.E Rd.KT e) = algebraMap g.Eb D.K' (e : g.Eb)
  fg : ∃ s : Finset Rd.KT, IntermediateField.adjoin L.E (s : Set Rd.KT) = ⊤
  ld : ∀ (n : ℕ) (f : Fin n → Rd.KT) (e : Fin n → g.Eb),
    ∑ i, algebraMap g.Eb D.K' (e i) * ι (f i) = 0 → (∃ i, e i ≠ 0) →
    ∃ e' : Fin n → g.Eb, (∀ i, e' i ∈ L.E) ∧ (∃ i, e' i ≠ 0) ∧ ∑ i, algebraMap g.Eb D.K' (e' i) * ι (f i) = 0
  gen : ∀ x : D.K', ∃ (n : ℕ) (e : Fin n → g.Eb) (f : Fin n → Rd.KT), x = ∑ i, algebraMap g.Eb D.K' (e i) * ι (f i)

@[reducible] def ResidueFieldForm.toFunctionFieldForm {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {D : NormalizedResidueFrame A ξ c} {L : FunctionFieldForm g A.K}
    {Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L} (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) : FunctionFieldForm g D.K' :=
  { L.toDiscreteSubfieldOver with FormField := Rd.KT, instFieldFormField := Rd.instFieldResidueField, instAlgebraSubfieldFormField := Rd.instAlgebraSubfieldResidueField, incl := Fm.ι, compat := Fm.compat, fg := Fm.fg, ld := Fm.ld, gen := Fm.gen }

structure BlowupFormHypotheses {kk : Type u} [Field kk] {g : RankOneBase kk} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c)
    (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') : Prop where
  noM : A.c.M = []
  mem : ξ ∈ A.variety
  ne : ξ ≠ ⊤
  hor : (1 : A.K) ∈ A.F.π ξ
  sst : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ)
  pos : 0 < c
  cut : ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c
  st : D.toFrame.IsStableIdeal a₁
  var : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁)
  good : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g D.K') R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianIdeal) R

def EventuallyNonemptyResidueFieldForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L, Nonempty (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd)

def EventuallyResidueSpaceEqForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs = Fm.toFunctionFieldForm.formSpace D.F'.X

def IsFormOfBlowupIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {D : NormalizedResidueFrame A ξ c} {L : FunctionFieldForm g A.K}
    {Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L} (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') (as : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation Rd.KT) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Fm.toFunctionFieldForm.formSpace D.F'.X) as ∧ (∃ n : ℕ, ∀ T ∈ Fm.toFunctionFieldForm.formSpace D.F'.X, algebraMap L.E Rd.KT L.subfieldUniformizer ^ n ∈ as T) ∧
    (∀ R ∈ D.F'.X, a₁ R = Fm.toFunctionFieldForm.extendIdeal R (as (Fm.toFunctionFieldForm.restrictSubalgebra R))) ∧
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Fm.toFunctionFieldForm.formSpace D.F'.X) as = Fm.toFunctionFieldForm.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁)

def EventuallyExistsFormOfBlowupIdeal {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), ∃ as, IsFormOfBlowupIdeal Fm a₁ as

def EventuallyLogSmoothVerticalPointsOfForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), ∀ T ∈ Fm.toFunctionFieldForm.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁),
      algebraMap L.E Rd.KT L.subfieldUniformizer ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn T → IsLogSmoothAt L.toDiscreteSubfieldOver (Fm.toFunctionFieldForm.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁)) T

def EventuallyPrincipalMinorsIdealOnForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) (ys : Fin c → L.FormField), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys →
      ∀ T ∈ Fm.toFunctionFieldForm.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁),
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys)) T

def EventuallyDilatationIdealStrictlyStable {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) (as : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation Rd.KT), IsFormOfBlowupIdeal Fm a₁ as →
      ∀ s₀ d : ℕ, IsStrictlyStable A L (L.formSpace A.variety) (pullbackIntegralClosureIdeal L.toDiscreteSubfieldOver (L.formSpace A.variety) Rd.ρs as s₀ d)

theorem eventuallyExistsAdmissibleIdealForm_of_fieldFormsDirected {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (h1 : EventuallyNonemptyResidueFieldForm g) (h2 : EventuallyResidueSpaceEqForm g) (h3 : EventuallyExistsFormOfBlowupIdeal g)
    (h4 : EventuallyLogSmoothVerticalPointsOfForm g) (h5 : EventuallyPrincipalMinorsIdealOnForm g) (h6 : EventuallyDilatationIdealStrictlyStable g) : EventuallyExistsAdmissibleIdealForm g := by
  intro A ξ c D a₁ hM hξ hne hπξ hsst hc hcut ha₁ hv₁ hg₁
  have hin : BlowupFormHypotheses A ξ c D a₁ := ⟨hM, hξ, hne, hπξ, hsst, hc, hcut, ha₁, hv₁, hg₁⟩
  have dir := (hd kk g A.K).1
  obtain ⟨L₀, hL₀⟩ := EventuallyLarge.and dir (h1 A ξ c D a₁ hin) (EventuallyLarge.and dir (h2 A ξ c D a₁ hin) (EventuallyLarge.and dir (h3 A ξ c D a₁ hin)
    (EventuallyLarge.and dir (h4 A ξ c D a₁ hin) (EventuallyLarge.and dir (h5 A ξ c D a₁ hin) (h6 A ξ c D a₁ hin)))))
  refine ⟨L₀, fun L hL Rd ys hys => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hL₀ L hL
  obtain ⟨Fm⟩ := k1 Rd
  obtain ⟨as, has⟩ := k3 Rd Fm
  have e := k2 Rd Fm
  refine ⟨as, ?_, ?_, ?_, ?_, k6 Rd Fm as has⟩
  · rw [e]; exact has.1
  · rw [e]; exact has.2.1
  · rw [e, has.2.2.2, ← e]; exact k5 Rd Fm ys hys
  · rw [e, has.2.2.2]; exact k4 Rd Fm

def EventuallyResidueFieldNormalizationFinite {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L, Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation Rd.KT ∧ Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L.valuation (RatFunc Rd.KT)

theorem existsGoodDescentLevel_of_eventuallyExistsAdmissibleIdealForm {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u})
    (hEx : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => IsAdmissibleLevel A L) (hR : EventuallyHorizontalResidueFieldAtLevel g) (hG : EventuallyExistsMinGenAtLevel g) (hC : EventuallyEtaleHorizontalCutAtLevel g) (hK : EventuallyClosureIdealStrictlyStable g)
    (hF : EventuallyExistsAdmissibleIdealForm g) (hL2 : LevelPropertiesOfDiscrete g) (hResidueNormalizationFinite : EventuallyResidueFieldNormalizationFinite g) : ExistsGoodDescentLevel g := by
  intro A ξ c D a₁ hM hξ hne hπξ hsst hc hcut ha₁ hv₁ hg₁
  have dir := (hd kk g A.K).1
  obtain ⟨L, hL⟩ := EventuallyLarge.and dir (hEx A) (EventuallyLarge.and dir (hR A ξ hξ hne hπξ) (EventuallyLarge.and dir (hG A ξ c D.y hξ hπξ D.gen)
    (EventuallyLarge.and dir (hC A ξ c hM hξ hne hπξ hc hcut) (EventuallyLarge.and dir (hK A ξ hM hξ hsst)
      (EventuallyLarge.and dir (hF A ξ c D a₁ hM hξ hne hπξ hsst hc hcut ha₁ hv₁ hg₁) (hResidueNormalizationFinite A ξ hξ hne hπξ))))))
  obtain ⟨hok, ⟨⟨Rd⟩, hne', hhor⟩, ⟨ys, hys⟩, hcut', hkeep, hform, hnT⟩ := hL L le_rfl
  obtain ⟨as, h1, h2, h3, h4, h5⟩ := hform Rd ys hys
  exact ⟨L, ⟨⟨hok, Rd.KT, Rd.ρs, ys, as, hne', hhor, Rd.res, hys, hcut', h1, h2, h3, h4, hkeep, h5,
    hL2.nf A.K L, hL2.nft A.K L, (hnT Rd).1, (hnT Rd).2⟩⟩⟩

def IsStrictlyStableMulAddPow {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (I J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → V' ⊆ L.formSpace A.variety →
    IsStrictlyStable A L V' I → IsStrictlyStable A L V' J →
    IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I J) ∧ IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J) ∧ ∀ n, IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow I n)

def ExistsStableIdealOfLevelModel {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (L : FunctionFieldForm g A.K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), A.c.M = [] → ξ ∈ A.variety → IsAdmissibleLevel A L →
    DefinesLevelModel A L 𝔍 → (∀ S ∈ L.formSpace A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → (1 : L.FormField) ∈ 𝔍 S) →
    (∀ S' ∈ levelModel A L 𝔍, S' ≤ L.restrictSubalgebra ξ → IsLogChartPoint L (levelModel A L 𝔍) S') →
    ∃ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K, A.IsStableIdeal J ∧ (∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ J R) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J, R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R

def ExistsGoodBlowupNearHorizontalPoint {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c m : ℕ), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStablePrincipalIdeal A A.F.π → 0 < c →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 →
    ∃ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K, A.IsStableIdeal J ∧ (∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ J R) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J, R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R

theorem existsGoodBlowupNearHorizontalPoint_of_horizontalDilatation {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hNo : NoChainMembersOfStableMaximalIdeal g) (hRF : ExistsFunctionFieldResidueMap g) (hMG : ExistsMinGenOfCut g)
    (hRE : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE) (hFrameExtendsOnSector : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE) (hDS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE)
    (hJS : ExistsStableIdealBlowupGoodPrincipal g) (hGoodDescentLevel : ExistsGoodDescentLevel g) (hDil : HorizontalDilatation g) (hOps : IsStrictlyStableMulAddPow g) (hUp : ExistsStableIdealOfLevelModel g) : ExistsGoodBlowupNearHorizontalPoint g := by
  intro A ξ c m hξ hne hπξ hsst hπ hc hcut hcod hsm
  have hM := hNo A ξ hξ hne hπξ hsst
  obtain ⟨K', _, _, ρ, hρ, hff⟩ := hRF A ξ hξ hπξ
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ 0 c hξ hρ hsst hπξ hcut
    (fun R _ m hm => by rw [hM] at hm; cases hm) hM
  obtain ⟨y, hy⟩ := hMG A ξ c hξ hπξ (hcut ξ hξ le_rfl hπξ)
  let D : NormalizedResidueFrame A ξ c := ⟨K', ρ, F', c', pp, y, hres, hff, hy⟩
  have hE : D.toFrame.ExtendsEquivalenceOnSector := hFrameExtendsOnSector A K' F' c' pp ξ ρ A.F.π 0 c m 0 hres A.F.idl hπξ hcut (by omega) hcod hsm
  have hΔ : D.toFrame.IsStableIdeal D.jacobianIdeal := (hDS A K' F' c' ξ ρ A.F.π c y hres A.F.idl hsst hy hcut).1
  obtain ⟨a₁, ha₁, hv₁, hg₁⟩ := hJS D.toFrame D.jacobianIdeal hE hΔ
  obtain ⟨L, ⟨T⟩⟩ := hGoodDescentLevel A ξ c D a₁ hM hξ hne hπξ hsst hc hcut ha₁ hv₁ hg₁
  obtain ⟨s₀, d, e, hidl, hpow, hunit, hlg⟩ := hDil L.toDiscreteSubfieldOver L.FormField T.KT (L.formSpace A.variety) (L.restrictSubalgebra ξ) c T.ρs T.ys T.as T.ok.var
    ⟨ξ, hξ, rfl⟩ T.ne T.hor hc T.res T.gen T.ok.hor T.cut T.idl T.pow T.prin T.lg T.nfS T.nftS T.nfT T.nftT
  have h0 := T.keepJ0 s₀ d
  have hsub : L.formSpace A.variety ⊆ L.formSpace A.variety := subset_rfl
  have h1 := (hOps A L _ _ _ T.ok hsub h0 h0).2.2
  have h2 := (hOps A L _ _ _ T.ok hsub (h1 e) T.keepCl).1
  have h3 := (hOps A L _ _ _ T.ok hsub h2 (h1 (3 * e))).2.1
  have h4 := (hOps A L _ _ _ T.ok hsub h0 h3).1
  exact hUp A ξ L (dilatationIdeal L.toDiscreteSubfieldOver (L.formSpace A.variety) T.ρs T.as s₀ d e) hM hξ T.ok ⟨hidl, hpow, h4⟩ hunit hlg

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

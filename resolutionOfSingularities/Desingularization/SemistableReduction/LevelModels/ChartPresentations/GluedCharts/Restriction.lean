import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BallFamilies
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def IsStrictlyStable {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ F.X, ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presAt R) → PreservesCoeffs p.τ (J R)

structure IsRestriction (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) {ξ : Subalgebra k K}
    (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  mem : ξ ∈ F.X
  res : IsResidueMap ξ ρ
  X_eq : F'.X = restrictSpace F.X ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = restrictIdeal F.X ρ φ R'
  pc : ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : K) ∈ F.G.pc l ∧ ρ f = x
  tor : Induces ξ ρ c.tor c'.tor
  lifts : List.Forall₂ (fun (m : ChartFamily F.X) (m' : ChartFamily F'.X) => ∀ R' ∈ F'.X, ∀ R, LiesOverPoint F.X ρ R' R →
    (∀ p' ∈ m'.presAt R', ∃ p ∈ m.presAt R, Induces ξ ρ p p') ∧ ∀ p ∈ m.presAt R, ∃ p' ∈ m'.presAt R', Induces ξ ρ p p') c.M c'.M
end
section
variable {k : Type u} [Field k]

def IsPrincipalStable (A : UniformizerFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.IsStableIdeal J ∧ ∀ R ∈ A.space, IsPrincipalAt J R

structure ClosureSncHypotheses (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop where
  mem : ξ ∈ A.space
  ne : ξ ≠ ⊤
  inv : IsStrictlyStable A.c (closureIdeal ξ)
  phi : IsPrincipalStable A φ
  unit : (1 : A.K) ∈ φ ξ
  sig : IsPrincipalStable A σ
  le : ∀ R ∈ A.space, φ R ⊆ σ R
  E_st : ∀ i, IsPrincipalStable A (E i)
  cut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → CutWithBoundaryIdeals A.F.π ξ R E c
  rc : c = 0 ∨ r = 0
  snc : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R ∧ c = 0
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def StrictStabilityProperties : Prop := ∀ (A : UniformizerFrame k),
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π → IsStrictlyStable A.c J → A.IsStableIdeal J) ∧
  (∀ J, A.IsStableIdeal J → A.IsStableIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J)) ∧ (∀ J, IsPrincipalStable A J → IsStrictlyStable A.c J) ∧ IsStrictlyStable A.c oneIdeal ∧
  (∀ I J, IsStrictlyStable A.c I → IsStrictlyStable A.c J → IsStrictlyStable A.c (mulIdeal I J) ∧ IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, IsStrictlyStable A.c (powIdeal I n)) ∧
  (∀ r (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K), (∀ i, IsStrictlyStable A.c (E i)) → IsStrictlyStable A.c (sumIdeal E)) ∧
  (∀ ξ ∈ A.space, (∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ)) → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, ∀ J, IsStrictlyStable A.c J → J ξ ⊆ ξ → Desingularization.LogRegularModels.radical ξ (J ξ) = Desingularization.LogRegularModels.nonUnits ξ → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∉ A.F.π ξ → A.IsStableIdeal (closureIdeal ξ)) ∧
  ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → IsStrictlyStable A.c J → A.F.G.IsInvariantIdeal A.space J ∧ ∀ M, A.IsStableIdeal (addIdeal J (powIdeal A.F.π M))

def RestrictionPreservesStability : Prop := ∀ (A : UniformizerFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X)
  (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), IsRestriction A.F F' A.c c' ρ φ → A.IsStableIdeal φ → IsStrictlyStable A.c (closureIdeal ξ) →
  (∀ σ, A.IsStableIdeal σ → (∀ R ∈ A.space, φ R ⊆ Desingularization.LogRegularModels.radical R (σ R)) → c'.IsStable F'.X (restrictIdeal A.space ρ σ)) ∧
  ∀ J', c'.IsStable F'.X J' → A.IsStableIdeal (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧ IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧
    ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R ∧ φ R ⊆ Desingularization.LogRegularModels.radical R (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R)
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc

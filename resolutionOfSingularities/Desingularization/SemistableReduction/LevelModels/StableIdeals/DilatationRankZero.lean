import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

def SemistableDilatationRankZero (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (c : ℕ) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →ₐ[kk] K')
    (y : Fin c → B.K) (a : Desingularization.LogRegularModels.IdealSheaf kk K') (t' : LocalPresentation kk K') (hϖ : B.ϖ ∈ ξ),
    B.c.M = [] → ξ ∈ B.space → Desingularization.LogRegularModels.IsUnitIn ξ B.ϖ → 0 < c → IsResidueMap ξ ρ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (closureIdeal ξ) → IsMinimalGeneratingSystem ξ y →
    (∀ R ∈ B.space, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R B.ϖ → IsCutOutByBoundary B.F.π ξ R 0 c) →
    Induces ξ ρ B.c.tor t' → Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace B.space ρ) a → Desingularization.LogRegularModels.IsCosupportedIn (restrictSpace B.space ρ) a (Desingularization.SemistableReduction.Cubes.principalIdeal (ρ ⟨B.ϖ, hϖ⟩)) →
    (∀ R' ∈ restrictSpace B.space ρ, PreservesCoeffs t'.τ (a R')) →
    (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup (restrictSpace B.space ρ) a, IsSemistableAt (ρ ⟨B.ϖ, hϖ⟩) T ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback (restrictSpace B.space ρ) (mulInvMinorsIdeal B.space ρ y)) T) →
    ∃ J, B.IsStableIdeal J ∧ (∀ R ∈ B.space, Desingularization.LogRegularModels.IsUnitIn R B.ϖ → (1 : B.K) ∈ J R) ∧ ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space J, R ≤ ξ → IsSemistableAt B.ϖ R

end Desingularization.SemistableReduction.LevelSubrings

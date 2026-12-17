import Desingularization.SemistableReduction.LevelModels.StableIdeals.VerticalResolutionIdeal
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

structure SemistableUnitLocusSetting {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) : Prop where
  set : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.SncBoundaryPrincipalSetting B φ E
  ss : ∀ R ∈ B.space, (1 : B.K) ∈ φ R → IsSemistableAt B.ϖ R
  rad : ∀ R ∈ B.space, B.ϖ ∈ Desingularization.LogRegularModels.nonUnits R → ∀ m ∈ B.c.M, ∀ q ∈ m.presAt R, Desingularization.LogRegularModels.IsUnitIn R q.T → (1 : B.K) ∈ φ R

def StrataFinite (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K), SemistableUnitLocusSetting B φ E →
    {ξ | ∃ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r}.Finite ∧
    (∀ ξ r r', Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r' → r = r') ∧
    ∀ R ∈ B.space, (1 : B.K) ∈ φ R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (B.F.π R), IsSncLogCoord C → ∃ ξ, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ C.r ∧ R ≤ ξ

def StratumClosureCut (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (ξ : Subalgebra kk B.K) (r : ℕ),
    SemistableUnitLocusSetting B φ E → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r →
    B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (closureIdeal ξ) ∧ B.IsStableIdeal (closureIdeal ξ) ∧ (∀ R ∈ B.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (closureIdeal ξ) R) ∧
    ∃ α : Fin r → Fin N, ∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∈ φ R →
      (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ¬ R ≤ ξ') → IsSncCutWithBoundaryIdeals B.F.π B.ϖ ξ R (fun i => E (α i))

def SncBelowStrataInsert (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (D : Set (Subalgebra kk B.K))
    (ξ : Subalgebra kk B.K) (r : ℕ), SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r → D.Finite →
    (∀ ξ' ∈ D, (∃ r', 0 < r' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r') ∧ ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R) →
    (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ξ' ∈ D) →
    ∃ I', B.IsStableIdeal I' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I' ∧ ∀ ξ' ∈ insert ξ D, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I', R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R

def SncBelowStrataExists (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K), SemistableUnitLocusSetting B φ E →
    ∃ I, B.IsStableIdeal I ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I ∧ ∀ ξ r, 0 < r → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R

def OneIdealStableModelEq (kk : Type u) [Field kk] : Prop :=
  ∀ B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk, B.IsStableIdeal oneIdeal ∧ Desingularization.LogRegularModels.normalizedBlowup B.space oneIdeal = B.space

def FixesUniformizer {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair kk K j} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) (ϖ : K) : Prop :=
  c.tor.τ ϖ = C ϖ ∧ ∀ m ∈ c.M, ∀ i, (m.p i).τ ϖ = C ϖ

def RelativeLogSubmersiveAtVertical {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair kk K j} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) (ϖ : K) : Prop :=
  ∀ m ∈ c.M, ∀ R ∈ F.X, ϖ ∈ Desingularization.LogRegularModels.nonUnits R → ∀ q ∈ m.presAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R ϖ (composeList [c.tor, q])

abbrev sameUniformizerFrame {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F')
    (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : FixesUniformizer c' B.ϖ) (uv : RelativeLogSubmersiveAtVertical c' B.ϖ) : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk :=
  ⟨B.K, B.j, F', c', pp, B.ϖ, hπ, fx, uv⟩

def HasMultiplicityOneCoord {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (ϖ : K) (R : Subalgebra kk K) : Prop :=
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {ϖ})) (a : Fin C.r → ℕ) (i₁ : Fin C.r), (∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i) ∧ a i₁ = 1 ∧
    Desingularization.LogRegularModels.IsUnitIn R (ϖ * (∏ i, (C.e i : K) ^ a i)⁻¹)

def MultiplicityOneBelowStratum (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (ξ : Subalgebra kk B.K) (r : ℕ),
    SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r →
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R → HasMultiplicityOneCoord B.ϖ R

def InvariantOpenIsLevelFrame (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K),
    SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I) → B.F.G.IsCoveredByInvariantCharts V → V.Nonempty →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F') (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : FixesUniformizer c' B.ϖ)
      (uv : RelativeLogSubmersiveAtVertical c' B.ϖ), F'.X = V ∧ Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I ∧
      SemistableUnitLocusSetting (sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun l => Desingularization.LogRegularModels.pullback B.space (E l)) ∧
      (∀ ξ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint (sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) ξ r ↔ ξ ∈ V ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r) ∧
      ∀ J, B.IsStableIdeal J → (sameUniformizerFrame B F' c' pp hπ fx uv).IsStableIdeal (Desingularization.LogRegularModels.pullback B.space J)

def ClosureUpIsNormalizedBlowup (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K)
    (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X), SemistableUnitLocusSetting B φ E → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I →
    ∀ I', c'.IsStable F'.X I' → (∀ R ∈ F'.X, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R → (1 : B.K) ∈ I' R) →
    ∃ I'', B.IsStableIdeal I'' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I'' ∧ Desingularization.LogRegularModels.normalizedBlowup B.space I'' = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I')) ∧
      Desingularization.LogRegularModels.normalizedBlowup F'.X I' = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I'' | ∃ R ∈ F'.X, Desingularization.LogRegularModels.Dominates R' R}

end Desingularization.SemistableReduction.LevelSubrings

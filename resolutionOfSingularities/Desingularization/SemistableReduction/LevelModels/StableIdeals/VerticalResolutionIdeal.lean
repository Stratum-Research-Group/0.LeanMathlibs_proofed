import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

def IsSncCut {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) : Prop :=
  ∃ C : Desingularization.LogRegularModels.LogCoordinates R (π R), IsSncLogCoord C ∧ C.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (C.e i : K)) ∧
    Desingularization.LogRegularModels.IsUnitIn R (ϖ * (∏ i, (C.e i : K))⁻¹)

def IsSncCutWithBoundaryIdeals {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) {r : ℕ}
    (E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk K) : Prop :=
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (h : r = C.r), IsSncLogCoord C ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (C.e i : K)) ∧
    (∀ i, E i R = Desingularization.LogRegularModels.spanIn R {(C.e (Fin.cast h i) : K)}) ∧ Desingularization.LogRegularModels.IsUnitIn R (ϖ * (∏ i, (C.e i : K))⁻¹)

theorem IsSncCutWithBoundaryIdeals.cut {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {π : Desingularization.LogRegularModels.IdealSheaf kk K} {ϖ : K} {ξ R : Subalgebra kk K} {r : ℕ}
    {E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk K} (h : IsSncCutWithBoundaryIdeals π ϖ ξ R E) : IsSncCut π ϖ ξ R r := by
  obtain ⟨C, hr, h1, h2, _, h4⟩ := h
  exact ⟨C, h1, hr.symm, h2, h4⟩

def IsRestrictionWithUnit {kk K K' : Type u} [Field kk] [Field K] [Algebra kk K] [Field K'] [Algebra kk K'] {j : ℕ}
    (F : Desingularization.LogRegularModels.TorusInvariantPair kk K j) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' j) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) {ξ : Subalgebra kk K}
    (ρ : ξ →ₐ[kk] K') (φ : Desingularization.LogRegularModels.IdealSheaf kk K) : Prop :=
  Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsRestriction F F' c c'.toChartFamily ρ φ

def NoUnitRadiusOnZeroLocus {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) : Prop :=
  ∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∉ φ R → ∀ m ∈ B.c.M, ∀ q ∈ m.presAt R, ¬ Desingularization.LogRegularModels.IsUnitIn R q.T

structure VerticalSetting {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (r : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk B.K)
    (φ σ : Desingularization.LogRegularModels.IdealSheaf kk B.K) : Prop where
  mem : ξ ∈ B.space
  vert : B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ
  pos : 0 < r
  inv : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (closureIdeal ξ)
  phi : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable B φ
  unit : (1 : B.K) ∈ φ ξ
  sig : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable B σ
  le : ∀ R ∈ B.space, φ R ⊆ σ R
  E_st : ∀ i, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable B (E i)
  cut : ∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∈ φ R → IsSncCutWithBoundaryIdeals B.F.π B.ϖ ξ R E
  snc : ∀ R ∈ B.space, (1 : B.K) ∉ σ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.F.π R
  noUnitRadius : NoUnitRadiusOnZeroLocus B ξ φ

def ExistsResidueFieldOfFramePoint (kk : Type u) [Field kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk), ∀ ξ ∈ B.space, ∃ (K' : Type u) (_ : Field K') (_ : Algebra kk K') (ρ : ξ →ₐ[kk] K'), IsResidueMap ξ ρ

def ExistsVerticalRestriction (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →ₐ[kk] K')
    (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (r : ℕ), ξ ∈ B.space → B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ → 0 < r → IsResidueMap ξ ρ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (closureIdeal ξ) → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable B φ →
    (1 : B.K) ∈ φ ξ → (∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∈ φ R → IsSncCut B.F.π B.ϖ ξ R r) → NoUnitRadiusOnZeroLocus B ξ φ →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' B.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X), IsPrincipalUniformizer F' ∧ IsRestrictionWithUnit B.F F' B.c c' ρ φ

def RestrictionIdealIsStablePrincipal (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (r : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk B.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf kk B.K)
    (K' : Type u) [Field K'] [Algebra kk K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' B.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) (ρ : ξ →ₐ[kk] K'),
    VerticalSetting B ξ r E φ σ → IsRestrictionWithUnit B.F F' B.c c' ρ φ →
    c'.IsStable F'.X (restrictIdeal B.space ρ σ) ∧ (∀ R' ∈ F'.X, IsPrincipalAt (restrictIdeal B.space ρ σ) R') ∧
      ∀ R' ∈ F'.X, (1 : K') ∉ restrictIdeal B.space ρ σ R' → Desingularization.LogRegularModels.IsLogRegular F'.π R'

def OneIdealStableAndPrincipal (kk : Type u) [Field kk] : Prop :=
  ∀ T : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk, T.IsStable oneIdeal ∧ ∀ R ∈ T.space, IsPrincipalAt (oneIdeal : Desingularization.LogRegularModels.IdealSheaf kk T.K) R

def IsVerticalResolutionIdeal {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (φ σ J : Desingularization.LogRegularModels.IdealSheaf kk B.K) : Prop :=
  B.IsStableIdeal J ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c J ∧ (∀ R ∈ B.space, (1 : B.K) ∈ φ R → (1 : B.K) ∈ J R) ∧
    (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space J, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R) ∧ ∀ R ∈ B.space, σ R ⊆ φ R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π J R

def ExistsVerticalDilatation (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (r : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk B.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf kk B.K)
    (K' : Type u) [Field K'] [Algebra kk K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' B.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) (ρ : ξ →ₐ[kk] K') (a : Desingularization.LogRegularModels.IdealSheaf kk K'),
    VerticalSetting B ξ r E φ σ → IsRestrictionWithUnit B.F F' B.c c' ρ φ → IsPrincipalUniformizer F' → c'.IsStable F'.X a → (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T) →
    (∀ R' ∈ F'.X, restrictIdeal B.space ρ σ R' ⊆ F'.π R' → Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R') →
    ∃ s d e : ℕ, IsVerticalResolutionIdeal B ξ φ σ (weightedBlowupIdeal (preimageIdeal B.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e))

def ExistsVerticalResolutionIdeal (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (ξ : Subalgebra kk B.K) (r : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf kk B.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf kk B.K),
    VerticalSetting B ξ r E φ σ → ∃ J, IsVerticalResolutionIdeal B ξ φ σ J

theorem levelFrameStableIdeal_of_restriction_of_dilation (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (hK : ExistsResidueFieldOfFramePoint kk) (hExistsVerticalRestriction : ExistsVerticalRestriction kk) (hP : RestrictionIdealIsStablePrincipal kk)
    (h1 : OneIdealStableAndPrincipal kk) (hA : ∀ n, Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim kk n) (hE : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel kk) (hD : ExistsVerticalDilatation kk) : ExistsVerticalResolutionIdeal kk := by
  intro B ξ r E φ σ h
  obtain ⟨K', _, _, ρ, hρ⟩ := hK B ξ h.mem
  obtain ⟨F', c', pp, hres⟩ := hExistsVerticalRestriction B ξ K' ρ φ r h.mem h.vert h.pos hρ h.inv h.phi h.unit
    (fun R hR hle hu => (h.cut R hR hle hu).cut) h.noUnitRadius
  obtain ⟨hs, hp, hg⟩ := hP B ξ r E φ σ K' F' c' ρ h hres
  let T : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk := ⟨K', B.j, F', c', pp⟩
  obtain ⟨a, ha, hsnc, hmono⟩ := hE T oneIdeal (restrictIdeal B.space ρ σ) (hA T.effectiveDim T le_rfl) (h1 T).1 ⟨hs, hp⟩
    (fun R hR hu => ⟨hg R hR hu, (h1 T).2 R hR⟩)
  obtain ⟨s, d, e, hJ⟩ := hD B ξ r E φ σ K' F' c' ρ a h hres pp ha (fun R hR => (hsnc R hR).1) hmono
  exact ⟨_, hJ⟩

end Desingularization.SemistableReduction.LevelSubrings

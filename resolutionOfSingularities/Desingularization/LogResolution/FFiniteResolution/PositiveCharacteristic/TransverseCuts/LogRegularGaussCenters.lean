import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
section
variable {k : Type u} [Field k]
structure IsBoundaryComponentIdeals (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) : Prop where
  phi : A.IsStable φ
  st : ∀ l, A.IsStable (E l)
  loc : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → ∃ (C : LogCoordinates R (A.F.π R)) (α : Fin C.r ↪ Fin N), IsSimpleNormalCrossings C ∧
    (∀ i, E (α i) R = spanIn R {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : A.K) ∈ E l R
def IsPrincipalBoundaryComponentIdeals (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) : Prop :=
  IsBoundaryComponentIdeals A φ E ∧ ∀ R ∈ A.space, IsPrincipalAt φ R ∧ ∀ l, IsPrincipalAt (E l) R
def IsStratumGenericPoint (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (ξ : Subalgebra k A.K) (r : ℕ) : Prop :=
  ξ ∈ A.space ∧ (1 : A.K) ∈ φ ξ ∧ ∃ C : LogCoordinates ξ (A.F.π ξ), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = r
def IsIsoOffLocus (A : LocalizedFrame k) (φ I : IdealSheaf k A.K) : Prop := ∀ R ∈ A.space, (1 : A.K) ∈ φ R → R ∈ normalizedBlowup A.space I
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def ModelIsBlowupOfFrame : Prop := ∀ (A : LocalizedFrame k) (J : IdealSheaf k A.K) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X),
  BallAppending.IsLocalization A.F F' A.c c' J → F'.X = normalizedBlowup A.space J → ∀ I', c'.IsStableIdeal F'.X I' →
  (∃ I, A.IsStable I ∧ normalizedBlowup A.space I = normalizedBlowup F'.X I') ∧
  ∀ w ∈ A.F.normalizedTube, ∀ w' ∈ A.levelSet w, idealNorm F'.X I' w' = idealNorm F'.X I' w
def ExtendFromInvariantOpenIsStable : Prop := ∀ (A : LocalizedFrame k) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X), BallAppending.IsLocalization A.F F' A.c c' unitIdeal →
  ∀ I', c'.IsStableIdeal F'.X I' → A.IsStable (extendFromOpen F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I')) ∧ (∀ R ∈ F'.X, extendFromOpen F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I') R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I' R)) ∧
    normalizedBlowup F'.X I' = {R' ∈ normalizedBlowup A.space (extendFromOpen F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I')) | ∃ R ∈ F'.X, Dominates R' R}
def LocalizationPreservesProperties : Prop := ∀ (A : LocalizedFrame k) (J : IdealSheaf k A.K) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'),
  BallAppending.IsLocalization A.F F' A.c c' J →
  (∀ m s, A.HasCodimLE m → A.ResolvedForSmaller m s → (withFrame A F' c' pp).HasCodimLE m ∧ (withFrame A F' c' pp).ResolvedForSmaller m s) ∧
  (∀ I, A.IsStable I → (withFrame A F' c' pp).IsStable (pullback A.space I)) ∧ (∀ I, IsStablePrincipal A I → IsStablePrincipal (withFrame A F' c' pp) (pullback A.space I)) ∧
  (∀ R ∈ F'.X, F'.π R = A.boundaryIdeal R) ∧ (∀ I', ∀ R ∈ normalizedBlowup F'.X I', IsCoherentIdeal F'.X I' → (withFrame A F' c' pp).boundaryIdeal R = A.boundaryIdeal R) ∧
  (∀ ξ ∈ A.space, ξ ∈ F'.X → IsStrictlyStable A.c (closureIdeal ξ) → IsStrictlyStable c' (closureIdeal ξ)) ∧
  (∀ (N : ℕ) (E : Fin N → IdealSheaf k A.K) φ, IsBoundaryComponentIdeals A φ E → IsIsoOffLocus A φ J →
    IsBoundaryComponentIdeals (withFrame A F' c' pp) (pullback A.space φ) (fun l => pullback A.space (E l)) ∧
    (∀ R ∈ F'.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R) ∧
    ∀ ξ r, IsStratumGenericPoint (withFrame A F' c' pp) (pullback A.space φ) ξ r ↔ ξ ∈ F'.X ∧ IsStratumGenericPoint A φ ξ r)
def MonomialIdealProperties : Prop := ∀ (A : LocalizedFrame k),
  (∀ V J, IsOpenIn V A.space → A.F.G.IsCoveredByGradedCharts V → (∀ R ∈ V, IsLogRegular A.F.π R) → A.F.IsAdmissibleIdeal V J →
    (∀ R ∈ V, IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, IsMonomialIdeal A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) R) ∧
  (∀ V V₀ J, IsOpenIn V A.space → A.F.G.IsCoveredByGradedCharts V → (∀ R ∈ V, IsLogRegular A.F.π R) → IsOpenIn V₀ V → A.F.G.IsCoveredByGradedCharts V₀ →
    V₀.Nonempty → A.F.IsAdmissibleIdeal V₀ J → (∀ R ∈ V₀, IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, IsMonomialIdeal A.F.π (extendFromOpen V₀ J) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, IsLogRegular A.F.π R → IsMonomialIdeal A.F.π J R → IsMonomialIdeal A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) R ∧
    ∀ R' ∈ normalizedBlowup A.space J, Dominates R' R → IsLogRegular A.boundaryIdeal R') ∧
  (∀ R ∈ A.space, ∀ I J, IsMonomialIdeal A.F.π I R → IsMonomialIdeal A.F.π J R → IsMonomialIdeal A.F.π (mulIdeal I J) R ∧
    IsMonomialIdeal A.F.π (addIdeal I J) R ∧ ∀ n, IsMonomialIdeal A.F.π (powIdeal I n) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, IsPrincipalAt J R → IsMonomialIdeal A.F.π J R) ∧
  ∀ R ∈ A.space, (1 : A.K) ∈ A.F.π R → IsSimpleNormalCrossingsAt A.F.π R
def MonomializationCalculus : Prop := ∀ (A : LocalizedFrame k) (w : A.Point), w ∈ A.F.normalizedTube → ∀ I I' J, A.IsStable I → A.IsStable I' → A.IsStable J →
  (A.IsDominatedAt I I' w → A.IsDominatedAt I' J w → A.IsDominatedAt I J w) ∧ (A.IsDominatedAt I J w → A.IsDominatedAt I A.oneIdeal w) ∧ (A.IsDominatedAt I J w → IsLogRegularAtCenter A.F I w) ∧
  (∀ R, IsCenterOnBlowup A.F I w R → IsLogRegular A.boundaryIdeal R → IsPrincipalAt (pullback A.space J) R → A.IsDominatedAt I J w) ∧
  (∀ R, IsCenterOnBlowup A.F I w R → IsCenterOnBlowup A.F I' w R → IsLogRegular A.boundaryIdeal R → A.IsEquivalentAt I I' w) ∧
  (∀ R, IsCenterOnBlowup A.F I w R → A.IsDominatedAt I J w → ∃ m ∈ monomials A.boundaryIdeal R, A.idealNorm J w = w.v m) ∧ A.IsStable A.oneIdeal ∧ normalizedBlowup A.space A.oneIdeal = A.space
def LogResolutionOfLogRegularLocus : Prop := ∀ (A : LocalizedFrame k) (I : IdealSheaf k A.K), A.IsStable I → ∃ I', A.IsStable I' ∧ BirationalSubalgebras.LiesOver (normalizedBlowup A.space I') (normalizedBlowup A.space I) ∧
  (∀ R' ∈ normalizedBlowup A.space I', ∀ R ∈ normalizedBlowup A.space I, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R') ∧
  (∀ R ∈ normalizedBlowup A.space I, IsSimpleNormalCrossingsAt A.boundaryIdeal R → R ∈ normalizedBlowup A.space I') ∧ ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I A.oneIdeal w → A.IsEquivalentAt I' I w
def BlowupMonomializesOnLogRegularLocus : Prop := ∀ (A : LocalizedFrame k) (I Ψ : IdealSheaf k A.K), A.IsStable I → A.IsStable Ψ → ∃ I', A.IsStable I' ∧ BirationalSubalgebras.LiesOver (normalizedBlowup A.space I') (normalizedBlowup A.space I) ∧
  ∀ w ∈ A.F.normalizedTube, (A.IsDominatedAt I A.oneIdeal w → A.IsEquivalentAt I' I w) ∧ (A.IsDominatedAt I Ψ w → IsPrincipalAtCenter A.F I' Ψ w)
def LogRegularAndSncLociAreOpen : Prop := ∀ A : LocalizedFrame k, (∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ IsLogRegular A.F.π R) ∧
  ∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ IsSimpleNormalCrossingsAt A.F.π R
def GaussPointMemClass : Prop := ∀ (A : LocalizedFrame k), ∀ w ∈ A.F.normalizedTube, ∃ η, A.c.IsGaussPoint w η ∧ η ∈ A.levelSet w ∧ η.R ∈ A.space ∧
  (1 : A.K) ∈ A.F.π η.R ∧ IsStrictlyStable A.c (closureIdeal η.R)
def StrataFiniteness : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K), A.IsStable φ → (∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) →
  (∃ (N : ℕ) (E : Fin N → IdealSheaf k A.K), IsBoundaryComponentIdeals A φ E) ∧ {ξ | ∃ r, IsStratumGenericPoint A φ ξ r}.Finite ∧
  (∀ ξ r r', IsStratumGenericPoint A φ ξ r → IsStratumGenericPoint A φ ξ r' → r = r') ∧
  ∀ R ∈ A.space, (1 : A.K) ∈ φ R → ∀ C : LogCoordinates R (A.F.π R), IsSimpleNormalCrossings C → ∃ ξ, IsStratumGenericPoint A φ ξ C.r ∧ R ≤ ξ
def StratumClosureProperties : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) ξ r, IsBoundaryComponentIdeals A φ E → IsStratumGenericPoint A φ ξ r →
  0 < r → ξ ≠ ⊤ ∧ IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStable (closureIdeal ξ) ∧ (∀ R ∈ A.space, IsSimpleNormalCrossingsAt A.F.π R → IsMonomialIdeal A.F.π (closureIdeal ξ) R) ∧
  ∃ α : Fin r → Fin N, ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R →
    (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ¬ R ≤ ξ') → TransverseCutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0
def RestrictionLogRegularNearNbhd : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → IdealSheaf k A.K) (φ σ : IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K'),
  StratumHypotheses A ξ r c E φ σ → IsRestrictionToClosure A.F F' A.c c' ρ φ →
  (∀ R' ∈ F'.X, IsPrincipalAt (restrictIdeal A.space ρ σ) R' ∧ ((1 : K') ∉ restrictIdeal A.space ρ σ R' → IsLogRegular F'.π R' ∧ c = 0)) ∧
  ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∉ σ R → residueImage ρ R ∈ F'.X ∧ IsMonomialIdeal A.F.π (closureIdeal ξ) R ∧ IsMonomialIdeal A.F.π (sumIdeal E) R ∧
    (σ R ⊆ φ R → restrictIdeal A.space ρ σ (residueImage ρ R) ⊆ F'.π (residueImage ρ R)) ∧
    ∀ J', IsCoherentIdeal F'.X J' → IsMonomialIdeal F'.π J' (residueImage ρ R) → IsMonomialIdeal A.F.π (preimageIdeal A.space ρ J') R
def SncOnFiniteChartCover : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → IdealSheaf k A.K) (φ σ : IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K') (a : IdealSheaf k K'),
  StratumHypotheses A ξ r c E φ σ → IsRestrictionToClosure A.F F' A.c c' ρ φ → F'.IsAdmissibleIdeal F'.X a → (∀ T ∈ normalizedBlowup F'.X a, IsSimpleNormalCrossingsAt (pullback F'.X F'.π) T) →
  (c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGenerators ξ y ∧ (∀ T ∈ normalizedBlowup F'.X a, IsPrincipalAt (pullback F'.X (minorsIdeal A.space ρ y)) T) ∧
    IsCoherentIdeal F'.X (minorsIdeal A.space ρ y) ∧ ∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ A.space → O ≤ ξ →
    IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (minorsIdeal A.space ρ y) (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) →
  ∃ s d e : ℕ, ∀ R ∈ normalizedBlowup A.space (mulSumPowIdeal (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)),
    R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R
def ResolveDeepStrataInduction : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) (D : Set (Subalgebra k A.K))
  (ξ : Subalgebra k A.K) (r m s : ℕ), IsPrincipalBoundaryComponentIdeals A φ E → A.HasCodimLE m → A.ResolvedForSmaller m s → IsStratumGenericPoint A φ ξ r → s + 1 < r → D.Finite →
  (∀ ξ' ∈ D, (∃ r', 0 < r' ∧ IsStratumGenericPoint A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → IsSimpleNormalCrossingsAt A.F.π R) →
  (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ D) →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ' ∈ insert ξ D, ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ' → IsSimpleNormalCrossingsAt A.boundaryIdeal R
def ResolveDeepStrata : Prop := ∀ (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (m s : ℕ), A.IsStable φ → (∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) →
  A.HasCodimLE m → A.ResolvedForSmaller m s →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s + 1 < r → IsStratumGenericPoint A φ ξ r → ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

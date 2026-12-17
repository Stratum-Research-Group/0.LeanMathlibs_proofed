import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
section
variable {k : Type u} [Field k]
structure IsSncOffLocus (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop where
  phi : A.IsStable φ
  st : ∀ l, A.IsStable (E l)
  loc : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (α : Fin C.r ↪ Fin N), IsSncLogCoord C ∧
    (∀ i, E (α i) R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : A.K) ∈ E l R
def IsPrincipalSncOffLocus (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop :=
  IsSncOffLocus A φ E ∧ ∀ R ∈ A.space, IsPrincipalAt φ R ∧ ∀ l, IsPrincipalAt (E l) R
def IsGenericPointOfStratum (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (ξ : Subalgebra k A.K) (r : ℕ) : Prop :=
  ξ ∈ A.space ∧ (1 : A.K) ∈ φ ξ ∧ ∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ), IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r
def IsIsoOffLocus (A : LocalizedFrame k) (φ I : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := ∀ R ∈ A.space, (1 : A.K) ∈ φ R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def ModelAsFrame : Prop := ∀ (A : LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X),
  Cubes.IsFrameLocalization A.F F' A.c c' J → F'.X = Desingularization.LogRegularModels.normalizedBlowup A.space J → ∀ I', c'.IsStable F'.X I' →
  (∃ I, A.IsStable I ∧ Desingularization.LogRegularModels.normalizedBlowup A.space I = Desingularization.LogRegularModels.normalizedBlowup F'.X I') ∧
  ∀ w ∈ A.F.link, ∀ w' ∈ A.levelSet w, Desingularization.LogRegularModels.idealNorm F'.X I' w' = Desingularization.LogRegularModels.idealNorm F'.X I' w
def InvariantOpenClosureStable : Prop := ∀ (A : LocalizedFrame k) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X), Cubes.IsFrameLocalization A.F F' A.c c' oneIdeal →
  ∀ I', c'.IsStable F'.X I' → A.IsStable (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I')) ∧ (∀ R ∈ F'.X, Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') R = Desingularization.LogRegularModels.integralClosureIdeal R (I' R)) ∧
    Desingularization.LogRegularModels.normalizedBlowup F'.X I' = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Desingularization.LogRegularModels.Dominates R' R}
def LocalizationPreserves : Prop := ∀ (A : LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'),
  Cubes.IsFrameLocalization A.F F' A.c c' J →
  (∀ m s, A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s → (withFrame A F' c' pp).CodimLE m ∧ (withFrame A F' c' pp).ExistsIdealSeeingOfSmaller m s) ∧
  (∀ I, A.IsStable I → (withFrame A F' c' pp).IsStable (Desingularization.LogRegularModels.pullback A.space I)) ∧ (∀ I, IsStablePrincipal A I → IsStablePrincipal (withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space I)) ∧
  (∀ R ∈ F'.X, F'.π R = A.uniformizerIdeal R) ∧ (∀ I', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X I', Desingularization.LogRegularModels.IsCoherentIdeal F'.X I' → (withFrame A F' c' pp).uniformizerIdeal R = A.uniformizerIdeal R) ∧
  (∀ ξ ∈ A.space, ξ ∈ F'.X → IsStrictlyStable A.c (closureIdeal ξ) → IsStrictlyStable c' (closureIdeal ξ)) ∧
  (∀ (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) φ, IsSncOffLocus A φ E → IsIsoOffLocus A φ J →
    IsSncOffLocus (withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) (fun l => Desingularization.LogRegularModels.pullback A.space (E l)) ∧
    (∀ R ∈ F'.X, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R) ∧
    ∀ ξ r, IsGenericPointOfStratum (withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) ξ r ↔ ξ ∈ F'.X ∧ IsGenericPointOfStratum A φ ξ r)
def MonomialIdealProperties : Prop := ∀ (A : LocalizedFrame k),
  (∀ V J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular A.F.π R) → A.F.IsAdmissibleIdeal V J →
    (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R) ∧
  (∀ V V₀ J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular A.F.π R) → Desingularization.LogRegularModels.IsOpenSubspace V₀ V → A.F.G.IsCoveredByInvariantCharts V₀ →
    V₀.Nonempty → A.F.IsAdmissibleIdeal V₀ J → (∀ R ∈ V₀, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.LogRegularModels.extendByClosure V₀ J) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, Desingularization.LogRegularModels.IsLogRegular A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R ∧
    ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R') ∧
  (∀ R ∈ A.space, ∀ I J, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π I R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (mulIdeal I J) R ∧
    Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (addIdeal I J) R ∧ ∀ n, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (powIdeal I n) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, IsPrincipalAt J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) ∧
  ∀ R ∈ A.space, (1 : A.K) ∈ A.F.π R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R
def PrincipalizationCalculus : Prop := ∀ (A : LocalizedFrame k) (w : A.Point), w ∈ A.F.link → ∀ I I' J, A.IsStable I → A.IsStable I' → A.IsStable J →
  (A.ModelBoundsTaylorNorm I I' w → A.ModelBoundsTaylorNorm I' J w → A.ModelBoundsTaylorNorm I J w) ∧ (A.ModelBoundsTaylorNorm I J w → A.ModelBoundsTaylorNorm I A.unitIdeal w) ∧ (A.ModelBoundsTaylorNorm I J w → IsLogRegularAtCenterOnBlowup A.F I w) ∧
  (∀ R, IsCenterOnNormalizedBlowup A.F I w R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R → A.ModelBoundsTaylorNorm I J w) ∧
  (∀ R, IsCenterOnNormalizedBlowup A.F I w R → IsCenterOnNormalizedBlowup A.F I' w R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → A.BoundsMutually I I' w) ∧
  (∀ R, IsCenterOnNormalizedBlowup A.F I w R → A.ModelBoundsTaylorNorm I J w → ∃ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, A.idealNorm J w = w.v m) ∧ A.IsStable A.unitIdeal ∧ Desingularization.LogRegularModels.normalizedBlowup A.space A.unitIdeal = A.space
def ExistsLogResolutionGoodLocus : Prop := ∀ (A : LocalizedFrame k) (I : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable I → ∃ I', A.IsStable I' ∧ BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I') (Desingularization.LogRegularModels.normalizedBlowup A.space I) ∧
  (∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R') ∧
  (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I') ∧ ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I A.unitIdeal w → A.BoundsMutually I' I w
def ExistsBlowupPrincipalizesGoodLocus : Prop := ∀ (A : LocalizedFrame k) (I Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable I → A.IsStable Ψ → ∃ I', A.IsStable I' ∧ BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I') (Desingularization.LogRegularModels.normalizedBlowup A.space I) ∧
  ∀ w ∈ A.F.link, (A.ModelBoundsTaylorNorm I A.unitIdeal w → A.BoundsMutually I' I w) ∧ (A.ModelBoundsTaylorNorm I Ψ w → IsPrincipalAtCenterOnBlowup A.F I' Ψ w)
def GoodSncLociStableIdeals : Prop := ∀ A : LocalizedFrame k, (∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ Desingularization.LogRegularModels.IsLogRegular A.F.π R) ∧
  ∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R
def GaussPointMemClass : Prop := ∀ (A : LocalizedFrame k), ∀ w ∈ A.F.link, ∃ η, A.c.IsGaussPoint w η ∧ η ∈ A.levelSet w ∧ η.R ∈ A.space ∧
  (1 : A.K) ∈ A.F.π η.R ∧ IsStrictlyStable A.c (closureIdeal η.R)
def BoundaryStrataProperties : Prop := ∀ (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable φ → (∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) →
  (∃ (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K), IsSncOffLocus A φ E) ∧ {ξ | ∃ r, IsGenericPointOfStratum A φ ξ r}.Finite ∧
  (∀ ξ r r', IsGenericPointOfStratum A φ ξ r → IsGenericPointOfStratum A φ ξ r' → r = r') ∧
  ∀ R ∈ A.space, (1 : A.K) ∈ φ R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R), IsSncLogCoord C → ∃ ξ, IsGenericPointOfStratum A φ ξ C.r ∧ R ≤ ξ
def StratumClosureProperties : Prop := ∀ (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) ξ r, IsSncOffLocus A φ E → IsGenericPointOfStratum A φ ξ r →
  0 < r → ξ ≠ ⊤ ∧ IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStable (closureIdeal ξ) ∧ (∀ R ∈ A.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R) ∧
  ∃ α : Fin r → Fin N, ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R →
    (∀ ξ' r', r < r' → IsGenericPointOfStratum A φ ξ' r' → ¬ R ≤ ξ') → CutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0
def RestrictionGoodNearLocus : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K'),
  StratumHypotheses A ξ r c E φ σ → IsRestrictionToClosure A.F F' A.c c' ρ φ →
  (∀ R' ∈ F'.X, IsPrincipalAt (restrictIdeal A.space ρ σ) R' ∧ ((1 : K') ∉ restrictIdeal A.space ρ σ R' → Desingularization.LogRegularModels.IsLogRegular F'.π R' ∧ c = 0)) ∧
  ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∉ σ R → residueImage ρ R ∈ F'.X ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (sumIdeal E) R ∧
    (σ R ⊆ φ R → restrictIdeal A.space ρ σ (residueImage ρ R) ⊆ F'.π (residueImage ρ R)) ∧
    ∀ J', Desingularization.LogRegularModels.IsCoherentIdeal F'.X J' → Desingularization.LogRegularModels.IsMonomialIdeal F'.π J' (residueImage ρ R) → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (preimageIdeal A.space ρ J') R
def SncOfFiniteCoverBlowup : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K') (a : Desingularization.LogRegularModels.IdealSheaf k K'),
  StratumHypotheses A ξ r c E φ σ → IsRestrictionToClosure A.F F' A.c c' ρ φ → F'.IsAdmissibleIdeal F'.X a → (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T) →
  (c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y)) T) ∧
    Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
    IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) →
  ∃ s d e : ℕ, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (weightedBlowupIdeal (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)),
    R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R
def ExistsBlowupSncAtNextStratum : Prop := ∀ (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (D : Set (Subalgebra k A.K))
  (ξ : Subalgebra k A.K) (r m s : ℕ), IsPrincipalSncOffLocus A φ E → A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s → IsGenericPointOfStratum A φ ξ r → s < r → D.Finite →
  (∀ ξ' ∈ D, (∃ r', 0 < r' ∧ IsGenericPointOfStratum A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) →
  (∀ ξ' r', r < r' → IsGenericPointOfStratum A φ ξ' r' → ξ' ∈ D) →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ' ∈ insert ξ D, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R
def ExistsBlowupSncAboveStrata : Prop := ∀ (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (m s : ℕ), A.IsStable φ → (∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) →
  A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s →
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → IsGenericPointOfStratum A φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R
def ExistsStableSingularLocusIdeal : Prop := ∀ (A : LocalizedFrame k), ∀ ξ ∈ A.space, (1 : A.K) ∈ A.F.π ξ → ξ ≠ ⊤ → IsStrictlyStable A.c (closureIdeal ξ) →
  ∃ (c : ℕ) (b : Desingularization.LogRegularModels.IdealSheaf k A.K), 0 < c ∧ Desingularization.LogRegularModels.IsCoherentIdeal A.space b ∧ IsStrictlyStable A.c b ∧ (1 : A.K) ∈ b ξ ∧
    ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ b R → IsCutOutByBoundary A.F.π ξ R 0 c
def ChartsOfGaussPointSupport : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfSmaller m 0 → ∀ w ∈ A.F.link, ∀ η ∈ A.levelSet w, η.R ≠ ⊤ →
  IsStrictlyStable A.c (closureIdeal η.R) → ∀ J, A.IsStable J → ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm I J) w'
end Desingularization.SemistableReduction.SingularLocusIdeals

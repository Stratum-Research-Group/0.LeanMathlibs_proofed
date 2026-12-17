import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
structure BoundaryComponentIdeals (A : LocalizedFrame vk) (φ : IdealSheaf vk A.K) {N : ℕ} (E : Fin N → IdealSheaf vk A.K) : Prop where
  phi : A.IsStableIdeal φ
  st : ∀ l, A.IsStableIdeal (E l)
  loc : ∀ R ∈ A.variety, (1 : A.K) ∈ φ R → ∃ (C : LogCoordinates R (A.F.π R)) (α : Fin C.r ↪ Fin N), IsSemistableCoordinates C ∧
    (∀ i, E (α i) R = span R {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : A.K) ∈ E l R
def IsStratumGenericPoint (A : LocalizedFrame vk) (φ : IdealSheaf vk A.K) (ξ : Subalgebra vk.integer A.K) (r : ℕ) : Prop :=
  ξ ∈ A.variety ∧ (1 : A.K) ∈ φ ξ ∧ ∃ C : LogCoordinates ξ (A.F.π ξ), IsSemistableCoordinates C ∧ C.c = 0 ∧ C.r = r
def IsIsomorphismOffZeroLocus (A : LocalizedFrame vk) (φ I : IdealSheaf vk A.K) : Prop := ∀ R ∈ A.variety, (1 : A.K) ∈ φ R → R ∈ normalizedBlowup A.variety I
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
def StableIdealOnModelDescends : Prop := ∀ (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X),
  CubeTowers.IsLocalization A.F F' A.c c' J → F'.X = normalizedBlowup A.variety J → ∀ I', c'.IsStableIdeal F'.X I' →
  (∃ I, A.IsStableIdeal I ∧ normalizedBlowup A.variety I = normalizedBlowup F'.X I') ∧
  ∀ w ∈ A.F.normalizedTube, ∀ w' ∈ A.levelSet w, idealNorm F'.X I' w' = idealNorm F'.X I' w
def ExtendStableIdealFromOpen : Prop := ∀ (A : LocalizedFrame vk) (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X), CubeTowers.IsLocalization A.F F' A.c c' oneIdeal →
  ∀ I', c'.IsStableIdeal F'.X I' → A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I')) ∧ (∀ R ∈ F'.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I') R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I' R)) ∧
    normalizedBlowup F'.X I' = {R' ∈ normalizedBlowup A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Dominates R' R}
def LocalizationPreservesStructure : Prop := ∀ (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealIsPrincipal F'),
  CubeTowers.IsLocalization A.F F' A.c c' J →
  (∀ m s, A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m s → (withFrame A F' c' pp).CodimLE m ∧ (withFrame A F' c' pp).ExtendsEquivalenceOnSmallerFrames m s) ∧
  (∀ I, A.IsStableIdeal I → (withFrame A F' c' pp).IsStableIdeal (pullback A.variety I)) ∧ (∀ I, IsStablePrincipalIdeal A I → IsStablePrincipalIdeal (withFrame A F' c' pp) (pullback A.variety I)) ∧
  (∀ R ∈ F'.X, F'.π R = A.boundaryIdeal R) ∧ (∀ I', ∀ R ∈ normalizedBlowup F'.X I', IsCoherentIdealSheaf F'.X I' → (withFrame A F' c' pp).boundaryIdeal R = A.boundaryIdeal R) ∧
  (∀ ξ ∈ A.variety, ξ ∈ F'.X → IsStrictlyStable A.c (closureIdeal ξ) → IsStrictlyStable c' (closureIdeal ξ)) ∧
  (∀ (N : ℕ) (E : Fin N → IdealSheaf vk A.K) φ, BoundaryComponentIdeals A φ E → IsIsomorphismOffZeroLocus A φ J →
    BoundaryComponentIdeals (withFrame A F' c' pp) (pullback A.variety φ) (fun l => pullback A.variety (E l)) ∧
    (∀ R ∈ F'.X, (1 : A.K) ∈ pullback A.variety φ R ↔ R ∈ A.variety ∧ (1 : A.K) ∈ φ R) ∧
    ∀ ξ r, IsStratumGenericPoint (withFrame A F' c' pp) (pullback A.variety φ) ξ r ↔ ξ ∈ F'.X ∧ IsStratumGenericPoint A φ ξ r)
def PrincipalizationRelationProperties : Prop := ∀ (A : LocalizedFrame vk) (w : A.Point), w ∈ A.F.normalizedTube → ∀ I I' J, A.IsStableIdeal I → A.IsStableIdeal I' → A.IsStableIdeal J →
  (A.BoundsIdealAt I I' w → A.BoundsIdealAt I' J w → A.BoundsIdealAt I J w) ∧ (A.BoundsIdealAt I J w → A.BoundsIdealAt I A.unitIdeal w) ∧ (A.BoundsIdealAt I J w → HasLogCoordinatesAtCenter A.F I w) ∧
  (∀ R, IsCenterOnModel A.F I w R → HasLogCoordinates A.boundaryIdeal R → IsPrincipalAt (pullback A.variety J) R → A.BoundsIdealAt I J w) ∧
  (∀ R, IsCenterOnModel A.F I w R → IsCenterOnModel A.F I' w R → HasLogCoordinates A.boundaryIdeal R → A.EquivalentAt I I' w) ∧
  (∀ R, IsCenterOnModel A.F I w R → A.BoundsIdealAt I J w → ∃ m ∈ monomials A.boundaryIdeal R, A.idealNorm J w = w.v m) ∧ A.IsStableIdeal A.unitIdeal ∧ normalizedBlowup A.variety A.unitIdeal = A.variety
def ExistsMonomialBlowupOnGoodLocus : Prop := ∀ (A : LocalizedFrame vk) (I Ψ : IdealSheaf vk A.K), A.IsStableIdeal I → A.IsStableIdeal Ψ → ∃ I', A.IsStableIdeal I' ∧ CommutativeAlgebra.IsOver (normalizedBlowup A.variety I') (normalizedBlowup A.variety I) ∧
  ∀ w ∈ A.F.normalizedTube, (A.BoundsIdealAt I A.unitIdeal w → A.EquivalentAt I' I w) ∧ (A.BoundsIdealAt I Ψ w → IsPrincipalAtCenter A.F I' Ψ w)
def GoodAndSemistableLociOpen : Prop := ∀ A : LocalizedFrame vk, (∃ φ, A.IsStableIdeal φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ HasLogCoordinates A.F.π R) ∧
  ∃ φ, A.IsStableIdeal φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ IsSemistableAt A.F.π R
def ExistsGaussPointInClass : Prop := ∀ (A : LocalizedFrame vk), ∀ w ∈ A.F.normalizedTube, ∃ η, A.c.IsGaussPoint w η ∧ η ∈ A.levelSet w ∧ η.R ∈ A.variety ∧
  (1 : A.K) ∈ A.F.π η.R ∧ IsStrictlyStable A.c (closureIdeal η.R)
def ExistsSingularLocusIdeal : Prop := ∀ (A : LocalizedFrame vk), ∀ ξ ∈ A.variety, (1 : A.K) ∈ A.F.π ξ → ξ ≠ ⊤ → IsStrictlyStable A.c (closureIdeal ξ) →
  ∃ (c : ℕ) (b : IdealSheaf vk A.K), 0 < c ∧ IsCoherentIdealSheaf A.variety b ∧ IsStrictlyStable A.c b ∧ (1 : A.K) ∈ b ξ ∧
    ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ b R → ClosureCutOutByCoordinates A.F.π ξ R 0 c
def ChartsWhenGaussPointHasSupport : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → ∀ w ∈ A.F.normalizedTube, ∀ η ∈ A.levelSet w, η.R ≠ ⊤ →
  IsStrictlyStable A.c (closureIdeal η.R) → ∀ J, A.IsStableIdeal J → ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

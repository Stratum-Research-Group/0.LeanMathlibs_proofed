import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def IsStrictlyStable {F : EquivariantVarietyWithBoundary vk K j} (c : PresentationChain F F.X) (J : IdealSheaf vk K) : Prop :=
  ∀ R ∈ F.X, ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R) → MapsCoeffsInto p.τ (J R)

def LiesOver (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (R' : Subalgebra vk.integer K') (R : Subalgebra vk.integer K) : Prop :=
  R ∈ X ∧ R ≤ ξ ∧ Dominates R' (residueImage ρ R)

def restrictedSpace (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') : ModelSpace vk K' :=
  {R' | ∃ R, LiesOver X ρ R' R ∧ R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ R))}

def restrictIdeal (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (J : IdealSheaf vk K) : IdealSheaf vk K' :=
  fun R' => span R' {z | ∃ R, LiesOver X ρ R' R ∧ z ∈ residueImageSet ρ (J R)}

def preimageIdeal (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (J' : IdealSheaf vk K') : IdealSheaf vk K :=
  fun R => {f | f ∈ R ∧ ∀ h : f ∈ ξ, ∀ R' ∈ restrictedSpace X ρ, LiesOver X ρ R' R → ρ ⟨f, h⟩ ∈ J' R'}

structure IsClosureRestriction (F : EquivariantVarietyWithBoundary vk K j) (F' : EquivariantVarietyWithBoundary vk K' j) (c : PresentationChain F F.X) (c' : PresentationChain F' F'.X) {ξ : Subalgebra vk.integer K}
    (ρ : ξ →ₐ[vk.integer] K') (φ : IdealSheaf vk K) : Prop where
  mem : ξ ∈ F.X
  hor : ∀ c : k, vk c ≤ 1 → c ≠ 0 → IsUnitIn ξ (algebraMap k K c)
  res : IsResidueMap ξ ρ
  X_eq : F'.X = restrictedSpace F.X ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = restrictIdeal F.X ρ φ R'
  pc : ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : K) ∈ F.G.pc l ∧ ρ f = x
  tor : InducesPresentation ξ ρ c.tor c'.tor
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R' ∈ F'.X, ∀ R, LiesOver F.X ρ R' R →
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧ ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', InducesPresentation ξ ρ p p') c.M c'.M

def idealSum {r : ℕ} (E : Fin r → IdealSheaf vk K) : IdealSheaf vk K := fun R => span R (⋃ i, E i R)

def weightedCenterIdeal (J E I : IdealSheaf vk K) (e b : ℕ) : IdealSheaf vk K := idealMul J (idealAdd E (idealAdd (idealMul (idealPow J e) I) (idealPow J (e + b))))

def minorsIdeal (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c : ℕ} (y : Fin c → K) : IdealSheaf vk K' :=
  fun R' => mulInvSpan R' {δ | ∃ R, LiesOver X ρ R' R ∧ δ ∈ conormalMinors ρ y (closureIdeal ξ R)}

def preimageChartIntegralClosure (O : Subalgebra vk.integer K) {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (φ : ξ) (S : Set K') (s d : ℕ) : Set K :=
  {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ / ρ φ ^ s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (GlobalPrincipalization.normalization (residueImage ρ O))
    ((Submodule.span (GlobalPrincipalization.normalization (residueImage ρ O)) S ^ d : Submodule (GlobalPrincipalization.normalization (residueImage ρ O)) K') : Set K')}
end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

abbrev withFrame (A : LocalizedFrame vk) (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealIsPrincipal F') : LocalizedFrame vk := ⟨A.K, A.j, F', c', pp⟩

def IsStablePrincipalIdeal (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) : Prop := A.IsStableIdeal J ∧ ∀ R ∈ A.variety, IsPrincipalAt J R

def IsSemistableWhereRadiusUnit (A : LocalizedFrame vk) : Prop := ∀ R ∈ A.variety, ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T → IsSemistableAt A.F.π R
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def NormalizedClosureRestrictionProperties : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (X : ModelSpace vk K)
  (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K'), IsSeparatedVariety X → ξ ∈ X → IsResidueMap ξ ρ →
  IsSeparatedVariety (restrictedSpace X ρ) ∧
  (∀ R' R₁ R₂, IsLocalSubalgebra R' → LiesOver X ρ R' R₁ → LiesOver X ρ R' R₂ → R₁ = R₂) ∧
  (∀ R ∈ X, R ≤ ξ → IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictedSpace X ρ, LiesOver X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictedSpace X ρ ∧ LiesOver X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ spec (residueImage ρ R)) ∧
  (∀ O, GlobalPrincipalization.IsAffineChart O → spec O ⊆ X → O ≤ ξ → ξ ∈ spec O ∧ GlobalPrincipalization.IsAffineChart (GlobalPrincipalization.normalization (residueImage ρ O)) ∧
    (∀ R', R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) ↔ R' ∈ restrictedSpace X ρ ∧ ∃ R ∈ spec O, LiesOver X ρ R' R) ∧
    ∀ J S, IsGeneratedOn O J S → IsGeneratedOn (GlobalPrincipalization.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S)) ∧
  (∀ J R' R, IsLocalSubalgebra R' → LiesOver X ρ R' R → restrictIdeal X ρ J R' = span R' (residueImageSet ρ (J R))) ∧
  ∀ J', IsCoherentIdealSheaf (restrictedSpace X ρ) J' → IsCoherentIdealSheaf X (preimageIdeal X ρ J') ∧ ∀ O, GlobalPrincipalization.IsAffineChart O → spec O ⊆ X → O ≤ ξ →
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'}
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

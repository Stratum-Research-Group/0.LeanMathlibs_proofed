import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def IsStrictlyStable {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : PresentationChain F F.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ F.X, ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R) → PreservesCoeffs p.τ (J R)

def LiesOverPoint (X : Desingularization.LogRegularModels.Model k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R' : Subalgebra k K') (R : Subalgebra k K) : Prop :=
  R ∈ X ∧ R ≤ ξ ∧ Desingularization.LogRegularModels.Dominates R' (residueImage ρ R)

def restrictSpace (X : Desingularization.LogRegularModels.Model k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') : Desingularization.LogRegularModels.Model k K' :=
  {R' | ∃ R, LiesOverPoint X ρ R' R ∧ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ R))}

def restrictIdeal (X : Desingularization.LogRegularModels.Model k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K' :=
  fun R' => Desingularization.LogRegularModels.spanIn R' {z | ∃ R, LiesOverPoint X ρ R' R ∧ z ∈ residueImageSet ρ (J R)}

def preimageIdeal (X : Desingularization.LogRegularModels.Model k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (J' : Desingularization.LogRegularModels.IdealSheaf k K') : Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ h : f ∈ ξ, ∀ R' ∈ restrictSpace X ρ, LiesOverPoint X ρ R' R → ρ ⟨f, h⟩ ∈ J' R'}

structure IsRestrictionToClosure (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j) (c : PresentationChain F F.X) (c' : PresentationChain F' F'.X) {ξ : Subalgebra k K}
    (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  mem : ξ ∈ F.X
  res : IsResidueMap ξ ρ
  X_eq : F'.X = restrictSpace F.X ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = restrictIdeal F.X ρ φ R'
  pc : ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : K) ∈ F.G.pc l ∧ ρ f = x
  tor : Induces ξ ρ c.tor c'.tor
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R' ∈ F'.X, ∀ R, LiesOverPoint F.X ρ R' R →
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, Induces ξ ρ p p') ∧ ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', Induces ξ ρ p p') c.M c'.M

def CutWithBoundaryIdeals (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ R : Subalgebra k K) {r : ℕ} (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K) (c : ℕ) : Prop :=
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c) (h : r = C.r), IsSncLogCoord C ∧
    closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))) ∧
    ∀ i, E i R = Desingularization.LogRegularModels.spanIn R {(C.e (Fin.cast h i) : K)}

def sumIdeal {r : ℕ} (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R (⋃ i, E i R)

def weightedBlowupIdeal (J E I : Desingularization.LogRegularModels.IdealSheaf k K) (e b : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := mulIdeal J (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))))

def mulInvMinorsIdeal (X : Desingularization.LogRegularModels.Model k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) : Desingularization.LogRegularModels.IdealSheaf k K' :=
  fun R' => mulInvIdeal R' {δ | ∃ R, LiesOverPoint X ρ R' R ∧ δ ∈ conormalMinors ρ y (closureIdeal ξ R)}

def chartPreimageIdeal (O : Subalgebra k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (φ : ξ) (S : Set K') (s d : ℕ) : Set K :=
  {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ / ρ φ ^ s ∈ Desingularization.LogRegularModels.integralClosureIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O))
    ((Submodule.span (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S ^ d : Submodule (Desingularization.LogRegularModels.normalization (residueImage ρ O)) K') : Set K')}
end
section
variable {k : Type u} [Field k]

abbrev withFrame (A : LocalizedFrame k) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F') : LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩

def IsStablePrincipal (A : LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.IsStable J ∧ ∀ R ∈ A.space, IsPrincipalAt J R

def SncWhereRadiusUnit (A : LocalizedFrame k) : Prop := ∀ R ∈ A.space, ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R

structure StratumHypotheses (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop where
  mem : ξ ∈ A.space
  ne : ξ ≠ ⊤
  inv : IsStrictlyStable A.c (closureIdeal ξ)
  phi : IsStablePrincipal A φ
  unit : (1 : A.K) ∈ φ ξ
  sig : IsStablePrincipal A σ
  le : ∀ R ∈ A.space, φ R ⊆ σ R
  E_st : ∀ i, IsStablePrincipal A (E i)
  cut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → CutWithBoundaryIdeals A.F.π ξ R E c
  rc : c = 0 ∨ r = 0
  snc : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R ∧ c = 0
  usnc : SncWhereRadiusUnit A
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def SncLogCoordIsNormal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR),
  IsEssentiallyFiniteType R → IsSncLogCoord C → IsNormal R

def ExistsRestrictionToClosure : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → SncWhereRadiusUnit A →
  ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X), IsPrincipalUniformizer F' ∧ IsRestrictionToClosure A.F F' A.c c' ρ φ

def ConsequencesOfCut : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (ξ R : Subalgebra k K) (ρ : ξ →ₐ[k] K') (r c : ℕ), IsEssentiallyFiniteType R → ξ ∈ Desingularization.LogRegularModels.spec R → IsResidueMap ξ ρ → IsCutOutByBoundary π ξ R r c →
  Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ IsNormal (residueImage ρ R) ∧
  Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {1}) (residueImage ρ R) ∧ (∀ a ∈ Desingularization.LogRegularModels.monomials π R, ∀ b ∈ Desingularization.LogRegularModels.monomials π R, Desingularization.LogRegularModels.IsUnitIn ξ (a / b) → Desingularization.LogRegularModels.IsUnitIn R (a / b)) ∧
  ∀ (x : Fin r → K) (y : Fin c → K), Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range x ∪ Set.range y) → IsMinimalGeneratingSystem ξ (Fin.append x y)

def StratumSncForTrace : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ R : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (πR : Set K) (C : Desingularization.LogRegularModels.LogCoordinates R πR) (φ : ξ), IsEssentiallyFiniteType R → ξ ∈ Desingularization.LogRegularModels.spec R → IsResidueMap ξ ρ → IsSncLogCoord C →
  Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) → (φ : K) ∈ R → Desingularization.LogRegularModels.IsUnitIn ξ (φ : K) → πR ⊆ Desingularization.LogRegularModels.radical R {(φ : K)} →
  (∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (C.e i) → ∀ ξ' ∈ Desingularization.LogRegularModels.spec R, ξ' ≤ ξ → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (C.e i) → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (φ : K)) →
  closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) ∧ IsNormal (residueImage ρ R) ∧
  (∃ C' : Desingularization.LogRegularModels.LogCoordinates (residueImage ρ R) {ρ φ}, IsSncLogCoord C') ∧
  ∀ m' ∈ Desingularization.LogRegularModels.monomials (fun _ => {ρ φ}) (residueImage ρ R), ∃ m : ξ, (m : K) ∈ R ∧ (m : K) ≠ 0 ∧ πR ⊆ Desingularization.LogRegularModels.radical R {(m : K)} ∧ ρ m = m'

def NormalizedClosureProperties : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (X : Desingularization.LogRegularModels.Model k K)
  (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K'), Desingularization.LogRegularModels.IsNormalVariety X → ξ ∈ X → IsResidueMap ξ ρ →
  Desingularization.LogRegularModels.IsNormalVariety (restrictSpace X ρ) ∧
  (∀ R' R₁ R₂, IsLocalSubalgebra R' → LiesOverPoint X ρ R' R₁ → LiesOverPoint X ρ R' R₂ → R₁ = R₂) ∧
  (∀ R ∈ X, R ≤ ξ → IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictSpace X ρ, LiesOverPoint X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictSpace X ρ ∧ LiesOverPoint X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ Desingularization.LogRegularModels.spec (residueImage ρ R)) ∧
  (∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ X → O ≤ ξ → ξ ∈ Desingularization.LogRegularModels.spec O ∧ Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ∧
    (∀ R', R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ↔ R' ∈ restrictSpace X ρ ∧ ∃ R ∈ Desingularization.LogRegularModels.spec O, LiesOverPoint X ρ R' R) ∧
    ∀ J S, IsGeneratedOn O J S → IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S)) ∧
  (∀ J R' R, IsLocalSubalgebra R' → LiesOverPoint X ρ R' R → restrictIdeal X ρ J R' = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (J R))) ∧
  ∀ J', Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace X ρ) J' → Desingularization.LogRegularModels.IsCoherentIdeal X (preimageIdeal X ρ J') ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ X → O ≤ ξ →
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'}

def StrictlyStableProperties : Prop := ∀ (A : LocalizedFrame k),
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π → IsStrictlyStable A.c J → A.IsStable J) ∧
  (∀ J, A.IsStable J → A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J)) ∧ (∀ J, IsStablePrincipal A J → IsStrictlyStable A.c J) ∧ IsStrictlyStable A.c oneIdeal ∧
  (∀ I J, IsStrictlyStable A.c I → IsStrictlyStable A.c J → IsStrictlyStable A.c (mulIdeal I J) ∧ IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, IsStrictlyStable A.c (powIdeal I n)) ∧
  (∀ r (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K), (∀ i, IsStrictlyStable A.c (E i)) → IsStrictlyStable A.c (sumIdeal E)) ∧
  (∀ ξ ∈ A.space, (∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ)) → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, ∀ J, IsStrictlyStable A.c J → J ξ ⊆ ξ → Desingularization.LogRegularModels.radical ξ (J ξ) = Desingularization.LogRegularModels.nonUnits ξ → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∉ A.F.π ξ → A.IsStable (closureIdeal ξ)) ∧
  ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → IsStrictlyStable A.c J → A.F.G.IsInvariantIdeal A.space J ∧ ∀ M, A.IsStable (addIdeal J (powIdeal A.F.π M))

def StableIdealsRestrictAndPullBack : Prop := ∀ (A : LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X)
  (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), IsRestrictionToClosure A.F F' A.c c' ρ φ → A.IsStable φ → IsStrictlyStable A.c (closureIdeal ξ) →
  (∀ σ, A.IsStable σ → (∀ R ∈ A.space, φ R ⊆ Desingularization.LogRegularModels.radical R (σ R)) → c'.IsStable F'.X (restrictIdeal A.space ρ σ)) ∧
  ∀ J', c'.IsStable F'.X J' → A.IsStable (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧ IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧
    ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R ∧ φ R ⊆ Desingularization.LogRegularModels.radical R (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R)

def ExistsChartBlowupSnc : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (O ξ : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (r c : ℕ) (x : Fin r → K) (φ : ξ) (p : K) (S : Set K'),
  Desingularization.LogRegularModels.IsAffineChart O → ξ ∈ Desingularization.LogRegularModels.spec O → IsResidueMap ξ ρ → (φ : K) ∈ O → Desingularization.LogRegularModels.IsUnitIn ξ (φ : K) → (∀ i, x i ∈ O) → p ∈ O →
  p ∈ Desingularization.LogRegularModels.radical O {(φ : K)} → (∀ i, p ∈ Desingularization.LogRegularModels.radical O {x i}) →
  (∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R (φ : K) → CutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => Desingularization.LogRegularModels.spanIn R {x i}) c) →
  S.Finite → S ⊆ Desingularization.LogRegularModels.normalization (residueImage ρ O) → ρ φ ∈ Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S →
  (∀ a ∈ S, a ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a), Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {ρ φ}) T) →
  (c = 0 ∨ (r = 0 ∧ ∃ y : Fin c → K, IsMinimalGeneratingSystem ξ y ∧ ∀ a ∈ S, a ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a),
    ∃ g, g ≠ 0 ∧ Desingularization.LogRegularModels.spanIn T (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = Desingularization.LogRegularModels.spanIn T {g})) →
  ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ g ≠ 0, ∀ R',
    let Js := weightedBlowupIdeal (fun _ => chartPreimageIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O
    g ∈ Js → R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart O Js g) → R' ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {p}) R'

def ExistsStableSncModel : Prop := ∀ (B : LocalizedFrame k) (J σ : Desingularization.LogRegularModels.IdealSheaf k B.K), B.ExistsIdealSeeingOnRegion → B.IsStable J → IsStablePrincipal B σ →
  (∀ R ∈ B.space, (1 : B.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular B.F.π R ∧ IsPrincipalAt J R) →
  ∃ a, B.IsStable a ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J) R) ∧
    ∀ R ∈ B.space, σ R ⊆ B.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R

def ExistsStableIdealSncNearClosure : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c m s : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K),
  StratumHypotheses A ξ r c E φ σ → s < r + c → A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s →
  ∃ J, A.IsStable J ∧ (∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J R) ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R) ∧
    ∀ R ∈ A.space, σ R ⊆ φ R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R
end Desingularization.SemistableReduction.SingularLocusIdeals

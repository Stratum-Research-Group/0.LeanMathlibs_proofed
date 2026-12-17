import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
def IsStrictlyStable {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ F.X, ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R) → Preserves p.τ (J R)
def LiesOverInClosure (X : BirationalSpace k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R' : Subalgebra k K') (R : Subalgebra k K) : Prop :=
  R ∈ X ∧ R ≤ ξ ∧ Dominates R' (residueImage ρ R)
def restrictSpace (X : BirationalSpace k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') : BirationalSpace k K' :=
  {R' | ∃ R, LiesOverInClosure X ρ R' R ∧ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ R))}
def restrictIdeal (X : BirationalSpace k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (J : IdealSheaf k K) : IdealSheaf k K' :=
  fun R' => spanIn R' {z | ∃ R, LiesOverInClosure X ρ R' R ∧ z ∈ residueImageSet ρ (J R)}
def preimageIdeal (X : BirationalSpace k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (J' : IdealSheaf k K') : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ h : f ∈ ξ, ∀ R' ∈ restrictSpace X ρ, LiesOverInClosure X ρ R' R → ρ ⟨f, h⟩ ∈ J' R'}
structure IsRestrictionToClosure (F : TorusVarietyWithBoundary k K j) (F' : TorusVarietyWithBoundary k K' j) (c : PresentationChain F F.X) (c' : PresentationChain F' F'.X) {ξ : Subalgebra k K}
    (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k K) : Prop where
  mem : ξ ∈ F.X
  res : IsResidueMap ξ ρ
  X_eq : F'.X = restrictSpace F.X ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = restrictIdeal F.X ρ φ R'
  pc : ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : K) ∈ F.G.pc l ∧ ρ f = x
  tor : InducesPresentation ξ ρ c.tor c'.tor
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R' ∈ F'.X, ∀ R, LiesOverInClosure F.X ρ R' R →
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧ ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', InducesPresentation ξ ρ p p') c.M c'.M
def TransverseCutWithBoundaryIdeals (π : IdealSheaf k K) (ξ R : Subalgebra k K) {r : ℕ} (E : Fin r → IdealSheaf k K) (c : ℕ) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c) (h : r = C.r), IsSimpleNormalCrossings C ∧
    closureIdeal ξ R = spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))) ∧
    ∀ i, E i R = spanIn R {(C.e (Fin.cast h i) : K)}
def sumIdeal {r : ℕ} (E : Fin r → IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R (⋃ i, E i R)
def mulSumPowIdeal (J E I : IdealSheaf k K) (e b : ℕ) : IdealSheaf k K := mulIdeal J (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))))
def minorsIdeal (X : BirationalSpace k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) : IdealSheaf k K' :=
  fun R' => mulInverseIdeal R' {δ | ∃ R, LiesOverInClosure X ρ R' R ∧ δ ∈ conormalMinors ρ y (closureIdeal ξ R)}
def chartPreimagePowIdeal (O : Subalgebra k K) {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (φ : ξ) (S : Set K') (s d : ℕ) : Set K :=
  {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ / ρ φ ^ s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (GlobalPresentations.normalization (residueImage ρ O))
    ((Submodule.span (GlobalPresentations.normalization (residueImage ρ O)) S ^ d : Submodule (GlobalPresentations.normalization (residueImage ρ O)) K') : Set K')}
end
section
variable {k : Type u} [Field k]
abbrev withFrame (A : LocalizedFrame k) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F') : LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
def IsStablePrincipal (A : LocalizedFrame k) (J : IdealSheaf k A.K) : Prop := A.IsStable J ∧ ∀ R ∈ A.space, IsPrincipalAt J R
def IsSncWhereRadiusIsUnit (A : LocalizedFrame k) : Prop := ∀ R ∈ A.space, ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T → IsSimpleNormalCrossingsAt A.F.π R
structure StratumHypotheses (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → IdealSheaf k A.K) (φ σ : IdealSheaf k A.K) : Prop where
  mem : ξ ∈ A.space
  ne : ξ ≠ ⊤
  inv : IsStrictlyStable A.c (closureIdeal ξ)
  phi : IsStablePrincipal A φ
  unit : (1 : A.K) ∈ φ ξ
  sig : IsStablePrincipal A σ
  le : ∀ R ∈ A.space, φ R ⊆ σ R
  E_st : ∀ i, IsStablePrincipal A (E i)
  cut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → TransverseCutWithBoundaryIdeals A.F.π ξ R E c
  rc : c = 0 ∨ r = 0
  snc : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → IsSimpleNormalCrossingsAt A.F.π R ∧ c = 0
  usnc : IsSncWhereRadiusIsUnit A
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def NormalOfSncCoordinates : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR),
  IsEssentiallyFiniteType R → IsSimpleNormalCrossings C → IsNormal R
def ExistsRestrictionToClosure : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → IsSncWhereRadiusIsUnit A →
  ∃ (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X), BoundaryIdealPrincipal F' ∧ IsRestrictionToClosure A.F F' A.c c' ρ φ
def TransverseCutProperties : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (π : IdealSheaf k K)
  (ξ R : Subalgebra k K) (ρ : ξ →ₐ[k] K') (r c : ℕ), IsEssentiallyFiniteType R → ξ ∈ spec R → IsResidueMap ξ ρ → IsCutOutByBoundary π ξ R r c →
  Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ IsNormal (residueImage ρ R) ∧
  IsSimpleNormalCrossingsAt (fun _ => {1}) (residueImage ρ R) ∧ (∀ a ∈ monomials π R, ∀ b ∈ monomials π R, IsUnitIn ξ (a / b) → IsUnitIn R (a / b)) ∧
  ∀ (x : Fin r → K) (y : Fin c → K), nonUnitsIn ξ = spanIn ξ (Set.range x ∪ Set.range y) → IsMinimalGenerators ξ (Fin.append x y)
def SncOfTraceOnStratum : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ R : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (πR : Set K) (C : LogCoordinates R πR) (φ : ξ), IsEssentiallyFiniteType R → ξ ∈ spec R → IsResidueMap ξ ρ → IsSimpleNormalCrossings C →
  nonUnitsIn ξ = spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) → (φ : K) ∈ R → IsUnitIn ξ (φ : K) → πR ⊆ radicalIn R {(φ : K)} →
  (∀ i, IsUnitIn ξ (C.e i) → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' (C.e i) → ¬ IsUnitIn ξ' (φ : K)) →
  closureIdeal ξ R = spanIn R (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) ∧ IsNormal (residueImage ρ R) ∧
  (∃ C' : LogCoordinates (residueImage ρ R) {ρ φ}, IsSimpleNormalCrossings C') ∧
  ∀ m' ∈ monomials (fun _ => {ρ φ}) (residueImage ρ R), ∃ m : ξ, (m : K) ∈ R ∧ (m : K) ≠ 0 ∧ πR ⊆ radicalIn R {(m : K)} ∧ ρ m = m'
def ClosureNormalizationProperties : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (X : BirationalSpace k K)
  (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K'), IsNormalSeparatedVariety X → ξ ∈ X → IsResidueMap ξ ρ →
  IsNormalSeparatedVariety (restrictSpace X ρ) ∧
  (∀ R' R₁ R₂, IsLocalSubalgebra R' → LiesOverInClosure X ρ R' R₁ → LiesOverInClosure X ρ R' R₂ → R₁ = R₂) ∧
  (∀ R ∈ X, R ≤ ξ → IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictSpace X ρ, LiesOverInClosure X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictSpace X ρ ∧ LiesOverInClosure X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ spec (residueImage ρ R)) ∧
  (∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ X → O ≤ ξ → ξ ∈ spec O ∧ GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ O)) ∧
    (∀ R', R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) ↔ R' ∈ restrictSpace X ρ ∧ ∃ R ∈ spec O, LiesOverInClosure X ρ R' R) ∧
    ∀ J S, IsGeneratedOn O J S → IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S)) ∧
  (∀ J R' R, IsLocalSubalgebra R' → LiesOverInClosure X ρ R' R → restrictIdeal X ρ J R' = spanIn R' (residueImageSet ρ (J R))) ∧
  ∀ J', IsCoherentIdeal (restrictSpace X ρ) J' → IsCoherentIdeal X (preimageIdeal X ρ J') ∧ ∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ X → O ≤ ξ →
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) J'}
def StrictlyStableIdealProperties : Prop := ∀ (A : LocalizedFrame k),
  (∀ J, IsCoherentIdeal A.space J → IsCosupportedIn A.space J A.F.π → IsStrictlyStable A.c J → A.IsStable J) ∧
  (∀ J, A.IsStable J → A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J)) ∧ (∀ J, IsStablePrincipal A J → IsStrictlyStable A.c J) ∧ IsStrictlyStable A.c unitIdeal ∧
  (∀ I J, IsStrictlyStable A.c I → IsStrictlyStable A.c J → IsStrictlyStable A.c (mulIdeal I J) ∧ IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, IsStrictlyStable A.c (powIdeal I n)) ∧
  (∀ r (E : Fin r → IdealSheaf k A.K), (∀ i, IsStrictlyStable A.c (E i)) → IsStrictlyStable A.c (sumIdeal E)) ∧
  (∀ ξ ∈ A.space, (∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → Preserves p.τ (nonUnitsIn ξ)) → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, ∀ J, IsStrictlyStable A.c J → J ξ ⊆ ξ → radicalIn ξ (J ξ) = nonUnitsIn ξ → IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∉ A.F.π ξ → A.IsStable (closureIdeal ξ)) ∧
  ∀ J, IsCoherentIdeal A.space J → IsStrictlyStable A.c J → A.F.G.IsHomogeneousIdeal A.space J ∧ ∀ M, A.IsStable (addIdeal J (powIdeal A.F.π M))
def StableIdealsRestrict : Prop := ∀ (A : LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X)
  (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K), IsRestrictionToClosure A.F F' A.c c' ρ φ → A.IsStable φ → IsStrictlyStable A.c (closureIdeal ξ) →
  (∀ σ, A.IsStable σ → (∀ R ∈ A.space, φ R ⊆ radicalIn R (σ R)) → c'.IsStableIdeal F'.X (restrictIdeal A.space ρ σ)) ∧
  ∀ J', c'.IsStableIdeal F'.X J' → A.IsStable (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧ IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧
    ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R ∧ φ R ⊆ radicalIn R (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R)
def SncOnChartAfterBlowup : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (O ξ : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (r c : ℕ) (x : Fin r → K) (φ : ξ) (p : K) (S : Set K'),
  GlobalPresentations.IsAffineChart O → ξ ∈ spec O → IsResidueMap ξ ρ → (φ : K) ∈ O → IsUnitIn ξ (φ : K) → (∀ i, x i ∈ O) → p ∈ O →
  p ∈ radicalIn O {(φ : K)} → (∀ i, p ∈ radicalIn O {x i}) →
  (∀ R ∈ spec O, R ≤ ξ → IsUnitIn R (φ : K) → TransverseCutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => spanIn R {x i}) c) →
  S.Finite → S ⊆ GlobalPresentations.normalization (residueImage ρ O) → ρ φ ∈ radicalIn (GlobalPresentations.normalization (residueImage ρ O)) S →
  (∀ a ∈ S, a ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (GlobalPresentations.normalization (residueImage ρ O)) S a), IsSimpleNormalCrossingsAt (fun _ => {ρ φ}) T) →
  (c = 0 ∨ (r = 0 ∧ ∃ y : Fin c → K, IsMinimalGenerators ξ y ∧ ∀ a ∈ S, a ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (GlobalPresentations.normalization (residueImage ρ O)) S a),
    ∃ g, g ≠ 0 ∧ spanIn T (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = spanIn T {g})) →
  ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ g ≠ 0, ∀ R',
    let Js := mulSumPowIdeal (fun _ => chartPreimagePowIdeal O ρ φ S s d) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O
    g ∈ Js → R' ∈ spec (normalizedBlowupChart O Js g) → R' ≤ ξ → IsSimpleNormalCrossingsAt (fun _ => {p}) R'
def SncModelOfResolvable : Prop := ∀ (B : LocalizedFrame k) (J σ : IdealSheaf k B.K), B.HasRelativeResolution → B.IsStable J → IsStablePrincipal B σ →
  (∀ R ∈ B.space, (1 : B.K) ∉ σ R → IsLogRegular B.F.π R ∧ IsPrincipalAt J R) →
  ∃ a, B.IsStable a ∧ (∀ R ∈ normalizedBlowup B.space a, IsSimpleNormalCrossingsAt B.boundaryIdeal R ∧ IsPrincipalAt (pullback B.space J) R) ∧
    ∀ R ∈ B.space, σ R ⊆ B.F.π R → IsMonomialIdeal B.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) R
def ResolutionNearStratumClosure : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c m s : ℕ) (E : Fin r → IdealSheaf k A.K) (φ σ : IdealSheaf k A.K),
  StratumHypotheses A ξ r c E φ σ → c = 0 → s + 1 < r + c → A.HasCodimLE m → A.ResolvedForSmaller m s →
  ∃ J, A.IsStable J ∧ (∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J R) ∧ (∀ R ∈ normalizedBlowup A.space J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R) ∧
    ∀ R ∈ A.space, σ R ⊆ φ R → IsMonomialIdeal A.F.π J R
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k]

def CubePullbackIdeals : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : TorusVarietyWithBoundary k K j), IsCubeVariables i v N → BoundaryIdealPrincipal F →
  IsNormalSeparatedVariety (monomialCube i F.X F.π v N) ∧ ∀ J : IdealSheaf k K, IsCoherentIdeal F.X J →
    IsCoherentIdeal (monomialCube i F.X F.π v N) (pullbackIdeal i F.X J) ∧
    (∀ π₀ : IdealSheaf k K, IsCosupportedIn F.X J π₀ → IsCosupportedIn (monomialCube i F.X F.π v N) (pullbackIdeal i F.X J) (pullbackIdeal i F.X π₀)) ∧
    ∀ {j' : ℕ} (G' : TorusGrading k K' j'), (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (i f)) → (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (v a)) →
      G'.IsCoveredByGradedCharts (monomialCube i F.X F.π v N) ∧ (F.G.IsHomogeneousIdeal F.X J → G'.IsHomogeneousIdeal (monomialCube i F.X F.π v N) (pullbackIdeal i F.X J))

def CubeFrameExists : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : TorusVarietyWithBoundary k K j), IsCubeVariables i v N → BoundaryIdealPrincipal F →
  ∀ {j' : ℕ} (G' : TorusGrading k K' j'), (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (i f)) → (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (v a)) →
  ∃ F' : TorusVarietyWithBoundary k K' j', F'.X = monomialCube i F.X F.π v N ∧ F'.G = G' ∧ F'.π = pullbackIdeal i F.X F.π ∧ BoundaryIdealPrincipal F'

def CubeBlowupLiesOver : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : TorusVarietyWithBoundary k K j), IsCubeVariables i v N → BoundaryIdealPrincipal F →
  ∀ s, F.IsAdmissibleIdeal F.X s → ∀ y' ∈ normalizedBlowup (monomialCube i F.X F.π v N) (pullbackIdeal i F.X s), ∃ y ∈ normalizedBlowup F.X s, Dominates y' (y.map i) ∧
    (∀ y₁ ∈ normalizedBlowup F.X s, Dominates y' (y₁.map i) → y₁ = y) ∧
    (∃ g, g ∈ y ∧ g ≠ 0 ∧ pullback F.X F.π y = spanIn y {g} ∧ y' ∈ spec (cubeChartOfGenerator i y g v N)) ∧
    ∀ J : IdealSheaf k K, pullback (monomialCube i F.X F.π v N) (pullbackIdeal i F.X J) y' = spanIn y' (i '' pullback F.X J y)

def CubeFamilyLifts : Prop := ∀ (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : TorusVarietyWithBoundary k K' j'), IsCubeVariables i v N → F'.X = monomialCube i A.F.X A.F.π v N →
  F'.π = pullbackIdeal i A.F.X A.F.π → ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
    (∀ R' ∈ F'.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixingVariables i v p p') ∧
      (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixingVariables i v p p')) ∧
    m'.StabilizesIdeal F'.X (pullback F'.X F'.π) ∧
    (∀ l, (m'.p l).T = 0 ∨ ∀ R' ∈ spec (m'.A l), (m'.p l).T ∈ monomials (pullback F'.X F'.π) R')

def InducedPresentationsCommute : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (R' : Subalgebra k K') (p q : LocalPresentation k K) (p' q' : LocalPresentation k K'),
  IsCubeVariables i v N → R.map i ≤ R' → PresentationsCommute R p q → InducesFixingVariables i v p p' → InducesFixingVariables i v q q' → PresentationsCommute R' p' q'

def CubeTorusCommutesInduced : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra k K) (R' : Subalgebra k K') (tor q : LocalPresentation k K) (tor' q' : LocalPresentation k K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → R.map i ≤ R' → (∀ a, v a ∈ R') → PresentationsCommute R tor q → InducesFixingVariables i v q q' → PresentationsCommute R' tor' q'

def CubeLogSubmersiveOfLogSubmersive : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra k K) (R' : Subalgebra k K') (π : IdealSheaf k K) (π' : IdealSheaf k K') (g : K) (tor q : LocalPresentation k K) (tor' q' : LocalPresentation k K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → InducesFixingVariables i v q q' → IsPoint R → g ∈ R → g ≠ 0 → π R = spanIn R {g} → R' ∈ spec (cubeChartOfGenerator i R g v N) →
  Dominates R' (R.map i) → π' R' = spanIn R' {i g} → IsLogRegular π' R' →
  Preserves tor'.τ R' → Preserves q'.τ R' → (∀ f ∈ π' R', HasCoeffsIn (radicalIn R' (π' R')) (tor'.τ f) ∧ HasCoeffsIn (radicalIn R' (π' R')) (q'.τ f)) →
  IsLogSubmersive π R (wordExpansion [tor, q]) → IsLogSubmersive π' R' (wordExpansion [tor', q'])

def CubeChainLifts : Prop := ∀ (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : TorusVarietyWithBoundary k K' j') (σ : Fin j' ≃ Fin A.j ⊕ ι), IsCubeVariables i v N →
  F'.X = monomialCube i A.F.X A.F.π v N → F'.π = pullbackIdeal i A.F.X A.F.π →
  (∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e) →
  ∃ c' : PresentationChain F' F'.X, LiftsFamilies i v A.c.M c'.M
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

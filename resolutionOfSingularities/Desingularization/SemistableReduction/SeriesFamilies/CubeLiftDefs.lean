import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k]

def CubePullbackIdeals : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j), IsCubeVariables i v N → IsPrincipalUniformizer F →
  Desingularization.LogRegularModels.IsNormalVariety (cubeExtensionSpace i F.X F.π v N) ∧ ∀ J : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.IsCoherentIdeal F.X J →
    Desingularization.LogRegularModels.IsCoherentIdeal (cubeExtensionSpace i F.X F.π v N) (pullAlong i F.X J) ∧
    (∀ π₀ : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.IsCosupportedIn F.X J π₀ → Desingularization.LogRegularModels.IsCosupportedIn (cubeExtensionSpace i F.X F.π v N) (pullAlong i F.X J) (pullAlong i F.X π₀)) ∧
    ∀ {j' : ℕ} (G' : Desingularization.LogRegularModels.TorusGrading k K' j'), (∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.G f → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (i f)) → (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (v a)) →
      G'.IsCoveredByInvariantCharts (cubeExtensionSpace i F.X F.π v N) ∧ (F.G.IsInvariantIdeal F.X J → G'.IsInvariantIdeal (cubeExtensionSpace i F.X F.π v N) (pullAlong i F.X J))

def CubeIsFrame : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j), IsCubeVariables i v N → IsPrincipalUniformizer F →
  ∀ {j' : ℕ} (G' : Desingularization.LogRegularModels.TorusGrading k K' j'), (∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.G f → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (i f)) → (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (v a)) →
  ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j', F'.X = cubeExtensionSpace i F.X F.π v N ∧ F'.G = G' ∧ F'.π = pullAlong i F.X F.π ∧ IsPrincipalUniformizer F'

def CubeBlowupLiesOverBlowup : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j), IsCubeVariables i v N → IsPrincipalUniformizer F →
  ∀ s, F.IsAdmissibleIdeal F.X s → ∀ y' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i F.X F.π v N) (pullAlong i F.X s), ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s, Desingularization.LogRegularModels.Dominates y' (y.map i) ∧
    (∀ y₁ ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s, Desingularization.LogRegularModels.Dominates y' (y₁.map i) → y₁ = y) ∧
    (∃ g, g ∈ y ∧ g ≠ 0 ∧ Desingularization.LogRegularModels.pullback F.X F.π y = Desingularization.LogRegularModels.spanIn y {g} ∧ y' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i y g v N)) ∧
    ∀ J : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.pullback (cubeExtensionSpace i F.X F.π v N) (pullAlong i F.X J) y' = Desingularization.LogRegularModels.spanIn y' (i '' Desingularization.LogRegularModels.pullback F.X J y)

def CubeFamilyLifts : Prop := ∀ (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'), IsCubeVariables i v N → F'.X = cubeExtensionSpace i A.F.X A.F.π v N →
  F'.π = pullAlong i A.F.X A.F.π → ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
    (∀ R' ∈ F'.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixing i v p p') ∧
      (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixing i v p p')) ∧
    m'.IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π) ∧
    (∀ l, (m'.p l).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (m'.A l), (m'.p l).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R')

def CubeCommutingLifts : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (R' : Subalgebra k K') (p q : LocalPresentation k K) (p' q' : LocalPresentation k K'),
  IsCubeVariables i v N → R.map i ≤ R' → Commutes R p q → InducesFixing i v p p' → InducesFixing i v q q' → Commutes R' p' q'

def CubeTorusCommutesLifted : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra k K) (R' : Subalgebra k K') (tor q : LocalPresentation k K) (tor' q' : LocalPresentation k K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → R.map i ≤ R' → (∀ a, v a ∈ R') → Commutes R tor q → InducesFixing i v q q' → Commutes R' tor' q'

def CubeLogSubmersiveLifts : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra k K) (R' : Subalgebra k K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (π' : Desingularization.LogRegularModels.IdealSheaf k K') (g : K) (tor q : LocalPresentation k K) (tor' q' : LocalPresentation k K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → InducesFixing i v q q' → IsPoint R → g ∈ R → g ≠ 0 → π R = Desingularization.LogRegularModels.spanIn R {g} → R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N) →
  Desingularization.LogRegularModels.Dominates R' (R.map i) → π' R' = Desingularization.LogRegularModels.spanIn R' {i g} → Desingularization.LogRegularModels.IsLogRegular π' R' →
  PreservesCoeffs tor'.τ R' → PreservesCoeffs q'.τ R' → (∀ f ∈ π' R', HasCoeffsIn (Desingularization.LogRegularModels.radical R' (π' R')) (tor'.τ f) ∧ HasCoeffsIn (Desingularization.LogRegularModels.radical R' (π' R')) (q'.τ f)) →
  IsLogSubmersive π R (composeList [tor, q]) → IsLogSubmersive π' R' (composeList [tor', q'])

def CubeChainLifts : Prop := ∀ (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j') (σ : Fin j' ≃ Fin A.j ⊕ ι), IsCubeVariables i v N →
  F'.X = cubeExtensionSpace i A.F.X A.F.π v N → F'.π = pullAlong i A.F.X A.F.π →
  (∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e) →
  ∃ c' : PresentationChain F' F'.X, LiftsChain i v A.c.M c'.M
end Desingularization.SemistableReduction.BallFamilies

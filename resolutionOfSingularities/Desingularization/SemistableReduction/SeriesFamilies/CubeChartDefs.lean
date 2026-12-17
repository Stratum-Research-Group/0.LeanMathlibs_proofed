import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def cubeChart (i : K →ₐ[k] K') (R : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R))

def cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)))

def cubeGradedPiece [Fintype ι] {j : ℕ} (i : K →ₐ[k] K') (G : Desingularization.LogRegularModels.TorusGrading k K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) : Set K' :=
  {x | ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a}

def mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : MvPowerSeries σ K' := fun d => i (coeff d F)

def IsCubeVariables (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) : Prop :=
  (∀ a, 0 < N a) ∧ AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
end

variable (k : Type u) [Field k]

def CubeGradingDetermined : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι),
  IsCubeVariables i v N → (∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) →
  (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) ∧ G'.effectiveDim = G.effectiveDim ∧
    G'.torusRank = G.torusRank + Fintype.card ι

def ExistsCubeGrading : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j), IsCubeVariables i v N →
  ∃ (G' : Desingularization.LogRegularModels.TorusGrading k K' (j + Fintype.card ι)) (σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι),
    ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e

def CubePointLiesOverUniquePoint : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), IsCubeVariables i v N → Desingularization.LogRegularModels.IsNormalVariety X → Desingularization.LogRegularModels.IsCoherentIdeal X π →
  (∀ R ∈ X, IsPrincipalAt π R) → ∀ R' ∈ cubeExtensionSpace i X π v N, ∃ R ∈ X, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R π v N) ∧
    (∀ R₁ ∈ X, Desingularization.LogRegularModels.Dominates R' (R₁.map i) → R₁ = R) ∧ IsLocalSubalgebra (R'.comap i) ∧ Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧
    (∀ J : Desingularization.LogRegularModels.IdealSheaf k K, pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R)) ∧
    (∀ g, π R = Desingularization.LogRegularModels.spanIn R {g} → cubeChart i R π v N = cubeChartOfGenerator i R g v N ∧
      ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ Desingularization.LogRegularModels.radical R' {v a}) ∧
    ((1 : K') ∈ pullAlong i X π R' → (1 : K) ∈ π R ∧ R'.comap i ∈ Desingularization.LogRegularModels.spec R)

def CubeChartsOverPrincipalChart : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (A₀ : Subalgebra k K) (g : K),
  IsCubeVariables i v N → Desingularization.LogRegularModels.IsNormalVariety X → Desingularization.LogRegularModels.IsCoherentIdeal X π → Desingularization.LogRegularModels.IsAffineChart A₀ → Desingularization.LogRegularModels.spec A₀ ⊆ X → g ∈ A₀ → g ≠ 0 →
  (∀ R ∈ Desingularization.LogRegularModels.spec A₀, π R = Desingularization.LogRegularModels.spanIn R {g}) →
  Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
  Desingularization.LogRegularModels.spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ cubeExtensionSpace i X π v N ∧ ∃ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.Dominates R' (R.map i)} ∧
  ∀ {j j' : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j'), G.IsInvariant A₀ → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G g → (∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (i f)) →
    (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' (v a)) → G'.IsInvariant (cubeChartOfGenerator i A₀ g v N)

def CubeGoodOfGood : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (g : K) (π' : Desingularization.LogRegularModels.IdealSheaf k K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = Desingularization.LogRegularModels.spanIn R {g} → Desingularization.LogRegularModels.IsLogRegular π R →
  ∀ R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N), Desingularization.LogRegularModels.Dominates R' (R.map i) → π' R' = Desingularization.LogRegularModels.spanIn R' {i g} → Desingularization.LogRegularModels.IsLogRegular π' R'

def CubeTaylorMapsSubstitution : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (g : K) (π' : Desingularization.LogRegularModels.IdealSheaf k K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = Desingularization.LogRegularModels.spanIn R {g} →
  ∀ R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N), Desingularization.LogRegularModels.Dominates R' (R.map i) → π' R' = Desingularization.LogRegularModels.spanIn R' {i g} →
  ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (C' : Desingularization.LogRegularModels.LogCoordinates R' (π' R')) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K)
    (τ' : K' →ₐ[k] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K'),
  (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ → (∀ f, constantCoeff (τ' f) = f) → IsLogTranslation C' 1 τ' →
  (∃ c : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f))) ∧
  (∃ c : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)))
end Desingularization.SemistableReduction.BallFamilies

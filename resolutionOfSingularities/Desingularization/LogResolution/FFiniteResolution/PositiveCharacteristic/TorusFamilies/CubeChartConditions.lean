import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def cubeChart (i : K →ₐ[k] K') (R : Subalgebra k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  GlobalPresentations.normalization (Algebra.adjoin k ((R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R))

def cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  GlobalPresentations.normalization (Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)))

def cubeGradedPiece [Fintype ι] {j : ℕ} (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) : Set K' :=
  {x | ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a}

def mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : MvPowerSeries σ K' := fun d => i (coeff d F)

def IsCubeVariables (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) : Prop :=
  (∀ a, 0 < N a) ∧ AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
end

variable (k : Type u) [Field k]

def CubeGradingCharacterization : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι),
  IsCubeVariables i v N → (∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) →
  (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) ∧ G'.effectiveDimension = G.effectiveDimension ∧
    G'.rank = G.rank + Fintype.card ι

def CubeGradingExists : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (G : TorusGrading k K j), IsCubeVariables i v N →
  ∃ (G' : TorusGrading k K' (j + Fintype.card ι)) (σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι),
    ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e

def ExistsUniqueCenterOfMemMonomialCube : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : BirationalSpace k K) (π : IdealSheaf k K), IsCubeVariables i v N → IsNormalSeparatedVariety X → IsCoherentIdeal X π →
  (∀ R ∈ X, IsPrincipalAt π R) → ∀ R' ∈ monomialCube i X π v N, ∃ R ∈ X, Dominates R' (R.map i) ∧ R' ∈ spec (cubeChart i R π v N) ∧
    (∀ R₁ ∈ X, Dominates R' (R₁.map i) → R₁ = R) ∧ IsLocalSubalgebra (R'.comap i) ∧ Dominates (R'.comap i) R ∧
    (∀ J : IdealSheaf k K, pullbackIdeal i X J R' = spanIn R' (i '' J R)) ∧
    (∀ g, π R = spanIn R {g} → cubeChart i R π v N = cubeChartOfGenerator i R g v N ∧
      ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radicalIn R' {v a}) ∧
    ((1 : K') ∈ pullbackIdeal i X π R' → (1 : K) ∈ π R ∧ R'.comap i ∈ spec R)

def CubeChartsOverChart : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : BirationalSpace k K) (π : IdealSheaf k K) (A₀ : Subalgebra k K) (g : K),
  IsCubeVariables i v N → IsNormalSeparatedVariety X → IsCoherentIdeal X π → GlobalPresentations.IsAffineChart A₀ → spec A₀ ⊆ X → g ∈ A₀ → g ≠ 0 →
  (∀ R ∈ spec A₀, π R = spanIn R {g}) →
  GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
  spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ monomialCube i X π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map i)} ∧
  ∀ {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j'), G.IsGradedSubalgebra A₀ → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G g → (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (i f)) →
    (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G' (v a)) → G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N)

def CubePointGoodOfGood : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (π : IdealSheaf k K) (g : K) (π' : IdealSheaf k K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = spanIn R {g} → IsLogRegular π R →
  ∀ R' ∈ spec (cubeChartOfGenerator i R g v N), Dominates R' (R.map i) → π' R' = spanIn R' {i g} → IsLogRegular π' R'

def CubeTaylorMapsSubstitution : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (π : IdealSheaf k K) (g : K) (π' : IdealSheaf k K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = spanIn R {g} →
  ∀ R' ∈ spec (cubeChartOfGenerator i R g v N), Dominates R' (R.map i) → π' R' = spanIn R' {i g} →
  ∀ (C : LogCoordinates R (π R)) (C' : LogCoordinates R' (π' R')) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K'),
  (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation C 1 τ → (∀ f, constantCoeff (τ' f) = f) → IsLogTaylorTranslation C' 1 τ' →
  (∃ c : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f))) ∧
  (∃ c : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
